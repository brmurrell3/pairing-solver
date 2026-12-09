// The model of spec §2 for one (account, underlying) subproblem, specialized as spec §3.1
// describes, and the solve that reads it back. Every cost and validity decision comes from
// the Phase 1 engine; this file only decides which candidates to offer it.

#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <map>
#include <memory>
#include <optional>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>

#include "pairing/solver.hpp"

namespace pairing {

namespace {

double dollars(Money m) { return static_cast<double>(m.micros()) / Money::per_dollar; }

// Phase 1 rejects legs that do not form the structure with std::invalid_argument, so a
// candidate is whatever Phase 1 accepts.
template <class F>
bool accepted(F&& f, Requirement& out) {
    try {
        out = f();
        return true;
    } catch (const std::invalid_argument&) {
        return false;
    }
}

// 64-bit FNV-1a over a sequence of integers: the identity of a row or column in terms of
// series, not indices, so one book's basis can start another's (Model::row_key).
struct Key {
    std::uint64_t h = 0xcbf29ce484222325ULL;
    template <class T>
    Key& operator<<(T value) {
        const auto v = static_cast<std::uint64_t>(value);
        for (int b = 0; b < 8; ++b) {
            h ^= (v >> (8 * b)) & 0xff;
            h *= 0x100000001b3ULL;
        }
        return *this;
    }
    operator std::uint64_t() const { return h; }
};

struct Builder {
    const Portfolio& p;
    const RuleSet& r;
    std::int64_t lots;
    Model m;
    std::vector<std::int64_t> cap;  // lots per option position, then shares of stock
    std::vector<Money> unit;        // standalone requirement per lot or share
    int n;
    bool has_stock;

    std::int64_t compact_straddle_pairs;
    bool straddles_on;
    int straddle_chain_shorts;
    double walk_entries;
    Builder(const Portfolio& p_, const RuleSet& r_, std::int64_t lots_, std::int64_t compact, bool straddles_, int chain, double walk)
        : p(p_), r(r_), lots(lots_), compact_straddle_pairs(compact), straddles_on(straddles_), straddle_chain_shorts(chain),
          walk_entries(walk) {
        n = static_cast<int>(p.options.size());
        has_stock = p.stock.shares != 0;
        m.lots_per_contract = lots;
    }

    OptionLeg leg(int i, std::int64_t q) const { return lot_leg(p.options[i], q, lots); }
    StockLeg shares(std::int64_t q) const { return StockLeg{p.stock.shares < 0 ? -q : q, p.stock.price}; }
    int cap_index(int position) const { return position == stock_position ? n : position; }
    std::vector<std::int64_t> series_key;  // per position, filled by capacities()
    std::int64_t series(int position) const {
        if (position >= 0 && position < static_cast<int>(series_key.size())) return series_key[position];
        return series_hash(position);
    }
    std::int64_t series_hash(int position) const {
        if (position == stock_position || position == n) return static_cast<std::int64_t>(Key{} << 'T');
        const Option& o = p.options[position].option;
        Key k;
        k << 'S' << static_cast<int>(o.type) << o.strike.micros() << o.expiry.year << o.expiry.month << o.expiry.day
          << o.deliverable << static_cast<int>(o.style) << static_cast<int>(o.listing) << static_cast<int>(o.product)
          << (p.options[position].quantity > 0);
        return static_cast<std::int64_t>(k);
    }
    int row(double lo, double up, std::uint64_t key) {
        m.row_key.push_back(key);
        return m.lp.add_row(lo, up);
    }
    int column(double cost, double lo, double up, std::vector<Lp::Entry> entries, std::uint64_t key) {
        m.col_key.push_back(key);
        return m.lp.add_column(cost, lo, up, std::move(entries));
    }
    bool is(int i, OptionType t, int side) const {
        return p.options[i].option.type == t && (p.options[i].quantity > 0) == (side > 0);
    }

    void capacities() {
        for (int i = 0; i < n; ++i) {
            const OptionLeg& o = p.options[i];
            if (o.quantity == 0) throw std::invalid_argument("zero-quantity position");
            if (o.option.underlying != p.options.front().option.underlying)
                throw std::invalid_argument("a subproblem has one underlying");
            if (o.quantity < 0 && o.option.listing != Listing::listed)
                throw std::domain_error("uncovered OTC short options ((f)(2)(E)(iii)) are not implemented");
            cap.push_back(std::llabs(o.quantity) * lots);
            unit.push_back(separate({leg(i, 1)}, p.market, r).total());
        }
        cap.push_back(std::llabs(p.stock.shares));
        for (int i = 0; i < n; ++i) series_key.push_back(series_hash(i));
        unit.push_back(has_stock ? stock(shares(1), r).total() : Money{});
        for (int i = 0; i <= n; ++i) {
            if (i == n && !has_stock) {
                m.capacity_row.push_back(-1);
                continue;
            }
            m.capacity_row.push_back(row(0, static_cast<double>(cap[i]), Key{} << 'c' << series(i)));
            m.constant += unit[i] * cap[i];
        }
    }

    // A template's column costs its requirement less the standalone requirements it
    // replaces; one that saves nothing is never needed, since its legs can stay standalone.
    void add_template(StructureKind kind, std::vector<StructureLeg> legs, const Requirement& q) {
        Money saving = q.total();
        double ub = lp_infinity;
        std::vector<Lp::Entry> entries;
        for (const auto& l : legs) {
            int c = cap_index(l.position);
            saving -= unit[c] * l.quantity;
            ub = std::min(ub, static_cast<double>(cap[c]) / static_cast<double>(l.quantity));
            entries.push_back({m.capacity_row[c], static_cast<double>(l.quantity)});
        }
        if (saving >= Money{}) return;
        Key key;
        key << 't' << static_cast<int>(kind);
        for (const auto& l : legs) key << series(l.position) << l.quantity;
        column(dollars(saving), 0, ub, std::move(entries), key);
        m.integer.push_back(true);
        m.column.push_back({Model::Column::template_unit, static_cast<int>(m.templates.size())});
        m.templates.push_back({kind, std::move(legs)});
    }

    void templates() {
        const Market& mk = p.market;
        Requirement q;
        // R6: short put and short call in the smallest whole-lot ratio of equal share-equivalents.
        // Large classes of one lot size go through straddles(), which needs O(n) columns, not
        // one per pair; small classes and mixed lot sizes keep a template per pair.
        // The compact form is used only for classes with more pairs than
        // SolveOptions::compact_straddle_pairs: on
        // small books, branching on pair columns is faster (the 1,000-case HiGHS test took
        // 40 s with the compact form everywhere, against 18 s).
        const std::int64_t compact_pairs = compact_straddle_pairs;
        std::map<std::int64_t, std::vector<int>> by_size;
        for (int i = 0; i < n; ++i)
            if (straddles_on && p.options[i].quantity < 0) by_size[std::llabs(leg(i, 1).units())].push_back(i);
        std::set<std::int64_t> compact;
        for (const auto& [size, shorts] : by_size) {
            std::int64_t puts = 0, calls = 0;
            for (int i : shorts) (p.options[i].option.type == OptionType::put ? puts : calls) += 1;
            if (puts * calls > compact_pairs) {
                compact.insert(size);
                straddles(shorts);
            }
        }
        // Per-lot deliverables and units, computed once: leg() copies the position.
        std::vector<int> short_puts, short_calls;
        std::vector<std::int64_t> lot_w(n), lot_units(n);
        for (int i = 0; i < n; ++i) {
            const OptionLeg one = leg(i, 1);
            lot_w[i] = one.option.deliverable;
            lot_units[i] = std::llabs(one.units());
            if (is(i, OptionType::put, -1)) short_puts.push_back(i);
            if (is(i, OptionType::call, -1)) short_calls.push_back(i);
        }
        for (int i : short_puts) {
            if (!straddles_on) break;
            const bool compact_i = compact.count(lot_units[i]) > 0;
            for (int j : short_calls) {
                std::int64_t wi = lot_w[i], wj = lot_w[j];
                if (wi == wj && compact_i) continue;
                std::int64_t g = std::gcd(wi, wj), qi = wj / g, qj = wi / g;
                if (accepted([&] { return short_straddle(leg(i, qi), leg(j, qj), mk, r); }, q))
                    add_template(StructureKind::straddle, {{i, qi}, {j, qj}}, q);
            }
        }
        if (!has_stock) return;
        const bool long_stock = p.stock.shares > 0;
        // R7 and R8a: one lot of the option against the shares it delivers.
        for (int i = 0; i < n; ++i) {
            StockLeg s = shares(leg(i, 1).option.deliverable);
            StructureKind kind;
            bool ok;
            if (long_stock && is(i, OptionType::call, -1)) {
                kind = StructureKind::covered_call;
                ok = accepted([&] { return covered_call(s, leg(i, 1), mk, r); }, q);
            } else if (!long_stock && is(i, OptionType::put, -1)) {
                kind = StructureKind::covered_put;
                ok = accepted([&] { return covered_put(s, leg(i, 1), mk, r); }, q);
            } else if (long_stock && is(i, OptionType::put, +1)) {
                kind = StructureKind::protective_put;
                ok = accepted([&] { return protective_put(s, leg(i, 1), mk, r); }, q);
            } else if (!long_stock && is(i, OptionType::call, +1)) {
                kind = StructureKind::protective_call;
                ok = accepted([&] { return protective_call(s, leg(i, 1), mk, r); }, q);
            } else {
                continue;
            }
            if (ok) add_template(kind, {{stock_position, s.shares < 0 ? -s.shares : s.shares}, {i, 1}}, q);
        }
        // R8b–d: a call and a put on one lot each against the shares. Phase 1 needs both
        // options to cover the same shares and share an expiration, a conversion needs one
        // strike and a collar the put's strike below the call's; skipping other pairs only
        // saves calls it would reject. (Its rejections are exceptions, about 5 µs each:
        // trying every pair cost 70 ms of the 85 ms model build for a 1,000-series book.)
        // Puts by (expiration, deliverable), so each call meets only the puts it can pair with
        // (comparing every call with every put was a million pairs at 1,000 series).
        std::map<std::pair<Date, std::int64_t>, std::vector<int>> puts_by;
        for (int u = 0; u < n; ++u)
            if (p.options[u].option.type == OptionType::put)
                puts_by[{p.options[u].option.expiry, p.options[u].option.deliverable}].push_back(u);
        for (int c = 0; c < n; ++c) {
            if (p.options[c].option.type != OptionType::call) continue;
            auto match = puts_by.find({p.options[c].option.expiry, p.options[c].option.deliverable});
            if (match == puts_by.end()) continue;
            for (int u : match->second) {
                const OptionLeg &call = p.options[c], &put = p.options[u];
                std::int64_t w = leg(c, 1).option.deliverable;
                StockLeg s = shares(w);
                const bool same_strike = call.option.strike == put.option.strike;
                if (long_stock && call.quantity < 0 && put.quantity > 0) {
                    if (same_strike && accepted([&] { return conversion(s, leg(c, 1), leg(u, 1), mk, r); }, q))
                        add_template(StructureKind::conversion, {{stock_position, w}, {c, 1}, {u, 1}}, q);
                    if (put.option.strike < call.option.strike &&
                        accepted([&] { return collar(s, leg(u, 1), leg(c, 1), mk, r); }, q))
                        add_template(StructureKind::collar, {{stock_position, w}, {u, 1}, {c, 1}}, q);
                } else if (!long_stock && call.quantity > 0 && put.quantity < 0) {
                    if (same_strike && accepted([&] { return reverse_conversion(s, leg(c, 1), leg(u, 1), mk, r); }, q))
                        add_template(StructureKind::reverse_conversion, {{stock_position, w}, {c, 1}, {u, 1}}, q);
                }
            }
        }
    }

    // R6 for short puts and calls of one lot size. One lot of each costs the greater of the
    // two uncovered requirements plus the other's market value, so the pair saves
    // g = U − V of its cheaper leg (U uncovered, V market value), whatever the dearer leg
    // is. Order the class's shorts by (U, calls before puts): Phase 1 charges a tie as if
    // the put were dearer. Any put and call pair, the lower-ranked leg being the cheap one.
    // So each short gets two columns, its lots on the cheap side (saving g) and on the dear
    // side (saving nothing). Cheap puts must be matched to dearer calls and cheap calls to
    // dearer puts. Each is a transportation problem on a nested graph, feasible exactly when
    // the suffix condition of spec §3.1 item 4 holds over ranks (docs/proofs.md), with
    // equal totals. That replaces one template per pair: 57,600 of the 58,601 columns of a
    // 1,000-series book.
    void straddles(const std::vector<int>& shorts) {
        std::vector<std::tuple<Money, int, int>> order;  // (U per lot, 0 call / 1 put, position)
        bool puts = false, calls = false;
        for (int i : shorts) {
            const bool put = p.options[i].option.type == OptionType::put;
            (put ? puts : calls) = true;
            order.push_back({uncovered_short(leg(i, 1), p.market, r), put ? 1 : 0, i});
        }
        if (!puts || !calls) return;
        std::sort(order.begin(), order.end());
        const int cls = m.straddle_classes++;
        const std::int64_t cls_key = Key{} << 'q' << std::llabs(leg(shorts.front(), 1).units());
        const int k = static_cast<int>(order.size());
        std::vector<int> cheap(k, -1), dear(k, -1);
        // first[t] / last[t]: the lowest and highest rank of type t (0 call, 1 put).
        int first[2] = {k, k}, last[2] = {-1, -1};
        for (int rank = 0; rank < k; ++rank) {
            const int t = std::get<1>(order[rank]);
            first[t] = std::min(first[t], rank);
            last[t] = rank;
        }
        for (int rank = 0; rank < k; ++rank) {
            const auto [u, put, i] = order[rank];
            // The cheap side needs a dearer leg of the other type; the dear side a cheaper one.
            const bool above = last[1 - put] > rank, below = first[1 - put] < rank;
            Money saving = u - market_value(leg(i, 1));
            const double up = static_cast<double>(cap[i]);
            if (above && saving > Money{}) {
                cheap[rank] = column(-dollars(saving), 0, up, {{m.capacity_row[i], 1.0}}, Key{} << 'a' << cls_key << series(i));
                m.integer.push_back(true);
                m.column.push_back({Model::Column::straddle_cheap, cls, i, rank});
            }
            if (below) {
                dear[rank] = column(0, 0, up, {{m.capacity_row[i], 1.0}}, Key{} << 'b' << cls_key << series(i));
                m.integer.push_back(true);
                m.column.push_back({Model::Column::straddle_expensive, cls, i, rank});
            }
        }
        // For each direction (cheap puts against dear calls, cheap calls against dear puts):
        // total cheap lots equal total dear lots, and for every rank t the cheap lots ranked
        // t or higher do not exceed the dear lots ranked above t. Written directly those are
        // k suffix rows of O(k) entries (suffix_rows below): on a 5,000-series book 870,000 of
        // the basis's 935,000 nonzeros, and so most of every solve. Above
        // SolveOptions::straddle_chain_shorts shorts, a running balance over the
        // ranks that carry a column of this direction, highest first: A_j = A_{j+1} + dear_j
        // - cheap_j with A_j >= 0 and A_0 = 0. A_j is the dear lots ranked at or above a_j
        // less the cheap lots there, so at a cheap rank A_j = A_{j+1} - cheap_j >= 0 is that
        // rank's suffix row, and A_0 = 0 the total. Each row has at most 4 entries.
        if (k <= straddle_chain_shorts) {
            suffix_rows(order, cheap, dear, cls_key);
            return;
        }
        for (int cheap_type : {1, 0}) {
            std::vector<int> active;
            auto is_cheap = [&](int rank) { return std::get<1>(order[rank]) == cheap_type; };
            for (int rank = 0; rank < k; ++rank) {
                if ((is_cheap(rank) && cheap[rank] >= 0) || (!is_cheap(rank) && dear[rank] >= 0)) active.push_back(rank);
            }
            if (active.empty()) continue;
            // Contiguous runs of cheap legs followed by dear legs collapse into one balance
            // node: intermediate cheap legs are strictly below the block's dear legs, so
            // nonnegativity at the start of the block implies it at every leg inside.
            std::vector<std::size_t> block_start = {0};
            for (std::size_t j = 1; j < active.size(); ++j)
                if (is_cheap(active[j]) && !is_cheap(active[j - 1])) block_start.push_back(j);
            const std::size_t nb = block_start.size();
            std::vector<int> balance(nb), balance_row(nb);
            for (std::size_t b = 0; b < nb; ++b) {
                const std::size_t end = b + 1 < nb ? block_start[b + 1] : active.size();
                const std::int64_t at = series(std::get<2>(order[active[block_start[b]]]));
                balance_row[b] = row(0, 0, Key{} << 'v' << cls_key << cheap_type << at);
                balance[b] = column(0, 0, b == 0 ? 0 : lp_infinity, {{balance_row[b], 1.0}},
                                    Key{} << 'w' << cls_key << cheap_type << at);
                m.integer.push_back(false);
                m.column.push_back({Model::Column::straddle_balance, cls});
                for (std::size_t j = block_start[b]; j < end; ++j) {
                    const int rank = active[j];
                    if (is_cheap(rank)) m.lp.columns[cheap[rank]].push_back({balance_row[b], 1.0});
                    else m.lp.columns[dear[rank]].push_back({balance_row[b], -1.0});
                }
            }
            for (std::size_t b = 0; b + 1 < nb; ++b) m.lp.columns[balance[b + 1]].push_back({balance_row[b], -1.0});
        }
    }

    // The direct form: per direction a total row and suffix rows at cheap ranks where
    // an active dear leg appeared since the previous emitted row (consecutive cheap runs
    // share the same dear tail, so later rows in the run are implied by the first).
    void suffix_rows(const std::vector<std::tuple<Money, int, int>>& order, const std::vector<int>& cheap,
                     const std::vector<int>& dear, std::int64_t cls_key) {
        const int k = static_cast<int>(order.size());
        for (int cheap_type : {1, 0}) {
            int total = row(0, 0, Key{} << 'u' << cls_key << cheap_type);
            for (int rank = 0; rank < k; ++rank) {
                const int type = std::get<1>(order[rank]);
                if (type == cheap_type && cheap[rank] >= 0) m.lp.columns[cheap[rank]].push_back({total, 1.0});
                if (type != cheap_type && dear[rank] >= 0) m.lp.columns[dear[rank]].push_back({total, -1.0});
            }
            bool seen_dear_since_cheap = false;
            for (int t = 0; t < k; ++t) {
                const int type = std::get<1>(order[t]);
                if (type != cheap_type) {
                    if (dear[t] >= 0) seen_dear_since_cheap = true;
                    continue;
                }
                if (cheap[t] < 0 || !seen_dear_since_cheap) continue;
                seen_dear_since_cheap = false;
                // dear lots ranked above t, less cheap lots ranked t or higher, at least 0
                int row = this->row(0, lp_infinity, Key{} << 's' << cls_key << cheap_type << series(std::get<2>(order[t])));
                for (int rank = t; rank < k; ++rank) {
                    const int rtype = std::get<1>(order[rank]);
                    if (rtype == cheap_type && cheap[rank] >= 0) m.lp.columns[cheap[rank]].push_back({row, -1.0});
                    if (rtype != cheap_type && rank > t && dear[rank] >= 0) m.lp.columns[dear[rank]].push_back({row, 1.0});
                }
            }
        }
    }

    // A capacity row that only one column uses, with coefficient 1, repeats that column's
    // upper bound. In a market-maker book about 30% of the rows are of this kind (most
    // longs pair only through their group member). Each row costs every basis
    // factorization and solve a little, so they go. capacity_row is -1 for a dropped row;
    // the position's shadow price then comes from the column's reduced cost.
    void drop_single_capacity_rows() {
        Lp& lp = m.lp;
        std::vector<int> count(lp.rows(), 0), only(lp.rows(), -1);
        for (int j = 0; j < lp.cols(); ++j)
            for (const auto& e : lp.columns[j]) {
                ++count[e.row];
                only[e.row] = j;
            }
        std::vector<bool> drop(lp.rows(), false);
        for (int& row : m.capacity_row) {
            if (row < 0 || count[row] != 1) continue;
            const int j = only[row];
            double coef = 0;
            for (const auto& e : lp.columns[j])
                if (e.row == row) coef = e.value;
            if (coef != 1 || lp.col_lo[j] < lp.row_lo[row] || lp.col_up[j] > lp.row_up[row]) continue;
            drop[row] = true;
            m.capacity_column.resize(m.capacity_row.size(), -1);
            m.capacity_column[&row - m.capacity_row.data()] = j;
            row = -1;
        }
        std::vector<int> renumber(lp.rows(), -1);
        int next = 0;
        for (int i = 0; i < lp.rows(); ++i)
            if (!drop[i]) {
                renumber[i] = next;
                lp.row_lo[next] = lp.row_lo[i];
                lp.row_up[next] = lp.row_up[i];
                m.row_key[next] = m.row_key[i];
                ++next;
            }
        lp.row_lo.resize(next);
        lp.row_up.resize(next);
        m.row_key.resize(next);
        for (auto& col : lp.columns) {
            std::erase_if(col, [&](const Lp::Entry& e) { return drop[e.row]; });
            for (auto& e : col) e.row = renumber[e.row];
        }
        for (int& row : m.capacity_row)
            if (row >= 0) row = renumber[row];
        m.capacity_column.resize(m.capacity_row.size(), -1);
    }

    // R2b. A box's buy side is a long call and short put at one strike, its sell side a long
    // put and short call at another; Phase 1 decides the rest.
    void long_boxes() {
        auto same_series_but_type = [&](int a, int b) {
            const Option &x = p.options[a].option, &y = p.options[b].option;
            return x.strike == y.strike && x.expiry == y.expiry && x.deliverable == y.deliverable;
        };
        std::vector<std::pair<int, int>> buy, sell;
        // Candidates share a strike, so only positions at one strike are compared.
        std::map<Money, std::vector<int>> at_strike;
        for (int a = 0; a < n; ++a) at_strike[p.options[a].option.strike].push_back(a);
        for (const auto& [k, here] : at_strike)
            for (int a : here)
                for (int b : here) {
                    if (!same_series_but_type(a, b)) continue;
                    if (is(a, OptionType::call, +1) && is(b, OptionType::put, -1)) buy.push_back({a, b});
                    if (is(a, OptionType::put, +1) && is(b, OptionType::call, -1)) sell.push_back({a, b});
                }
        Requirement q;
        // Phase 1 takes European legs only, with the sell side's strike above the buy
        // side's; trying the rest only collects its rejections, at about 5 µs each.
        auto european = [&](int a) { return p.options[a].option.style == Style::european; };
        for (auto [lc, sp] : buy)
            for (auto [lp, sc] : sell) {
                if (p.options[lc].option.expiry != p.options[lp].option.expiry) continue;
                if (!european(lc) || !european(sp) || !european(lp) || !european(sc) ||
                    p.options[lp].option.strike <= p.options[lc].option.strike)
                    continue;
                std::vector<OptionLeg> legs = {leg(lc, 1), leg(sp, 1), leg(lp, 1), leg(sc, 1)};
                if (accepted([&] { return european_long_box(legs, r).requirement; }, q))
                    add_template(StructureKind::long_box, {{lc, 1}, {sp, 1}, {lp, 1}, {sc, 1}}, q);
            }
    }

    // One flexible max-loss group (spec §2) over candidate options. Rows: a loss row per
    // candidate strike, a balance equality per type in share-equivalents and, under the
    // pairwise reading, the suffix inequalities of spec §3.1 item 4 in place of flows.
    void group(const std::vector<int>& candidates, bool suffix_rows, std::int64_t g) {
        bool short_seen = false, long_seen = false;
        for (int i : candidates) (p.options[i].quantity < 0 ? short_seen : long_seen) = true;
        if (!short_seen || !long_seen) return;
        const int h = m.groups++;

        std::vector<Money> strikes;
        for (int i : candidates) strikes.push_back(p.options[i].option.strike);
        std::sort(strikes.begin(), strikes.end());
        strikes.erase(std::unique(strikes.begin(), strikes.end()), strikes.end());

        // The group's payoff at strike K_k is P_k = Σ x_i v_i(K_k), v_i being one lot's netted
        // value there (Phase 1's payoff_at). Rows t + P_k >= 0 make t the maximum loss. Written
        // out, each member would have a nonzero in every row where it pays: series × strikes
        // nonzeros, 937,000 in the basis of a 5,000-series book. With the puts balanced (a row
        // below), the payoff's slope between K_k and K_{k+1} is D_k, the units at strikes up to
        // K_k (spec §3.1 item 1), so
        //   P_0 = Σ x_i v_i(K_0),   P_k = P_{k-1} + (K_k - K_{k-1}) D_{k-1},
        //   D_k = D_{k-1} + Σ_{s_i = K_k} u_i x_i,
        // and each member sits in the D row of its strike and, for puts above K_0, the P_0 row.
        // A member's value is monotone in K, so its extremes are at K_0 and the top strike;
        // they bound P, t and (by units) D. That adds two rows and columns per strike and
        // gives a larger LU nucleus, which is slower on small books (a 1,000-series book
        // solved twice as slowly cold), so groups of fewer than walk_entries member-strike
        // pairs keep the direct rows, t + Σ x_i v_i(K_k) >= 0.
        const bool walk = static_cast<double>(candidates.size()) * static_cast<double>(strikes.size()) > walk_entries;
        auto value_at = [&](const OptionLeg& one, Money k) {
            const bool call = one.option.type == OptionType::call;
            const std::int64_t d = call ? k.micros() - one.option.strike.micros() : one.option.strike.micros() - k.micros();
            std::int64_t micros = 0;
            if (d > 0 && __builtin_mul_overflow(d, one.units(), &micros)) micros = payoff_at({one}, k).micros();
            return static_cast<double>(micros) / Money::per_dollar;
        };
        const int S = static_cast<int>(strikes.size());
        std::vector<double> v0(candidates.size()), worst(candidates.size()), best(candidates.size());
        double t_up = 0, best_sum = 0, long_units = 0, short_units = 0;
        for (std::size_t c = 0; c < candidates.size(); ++c) {
            const int i = candidates[c];
            const OptionLeg one = leg(i, 1);
            v0[c] = value_at(one, strikes.front());
            const double vt = value_at(one, strikes.back());
            worst[c] = std::min({0.0, v0[c], vt});
            best[c] = std::max({0.0, v0[c], vt});
            t_up += -worst[c] * static_cast<double>(cap[i]);
            best_sum += best[c] * static_cast<double>(cap[i]);
            (one.units() > 0 ? long_units : short_units) += static_cast<double>(std::llabs(one.units()) * cap[i]);
        }
        Model::Group gc;
        gc.t_up = t_up;
        gc.best_sum = best_sum;
        gc.short_units = short_units;
        gc.long_units = long_units;
        std::vector<int> loss_row(S), p_row(S), d_row(std::max(0, S - 1));
        std::vector<Lp::Entry> t_entries;
        for (int k = 0; k < S; ++k) {
            loss_row[k] = row(0, lp_infinity, Key{} << 'l' << g << strikes[k].micros());
            t_entries.push_back({loss_row[k], 1.0});
        }
        gc.loss = column(1.0, 0, t_up, std::move(t_entries), Key{} << 'L' << g);
        m.integer.push_back(false);
        m.column.push_back({Model::Column::loss, h});
        if (walk) {
        for (int k = 0; k < S; ++k) p_row[k] = row(0, 0, Key{} << 'p' << g << strikes[k].micros());
        for (int k = 0; k + 1 < S; ++k) d_row[k] = row(0, 0, Key{} << 'd' << g << strikes[k].micros());
        for (int k = 0; k < S; ++k) {
            std::vector<Lp::Entry> e = {{loss_row[k], 1.0}, {p_row[k], 1.0}};
            if (k + 1 < S) e.push_back({p_row[k + 1], -1.0});
            gc.payoff.push_back(column(0, -2.0 * t_up, 2.0 * best_sum, std::move(e), Key{} << 'P' << g << strikes[k].micros()));
            m.integer.push_back(false);
            m.column.push_back({Model::Column::payoff, h});
        }
        for (int k = 0; k + 1 < S; ++k) {
            const double width = dollars(strikes[k + 1] - strikes[k]);
            std::vector<Lp::Entry> e = {{d_row[k], 1.0}, {p_row[k + 1], -width}};
            if (k + 2 < S) e.push_back({d_row[k + 1], -1.0});
            gc.slope.push_back(column(0, -2.0 * short_units, 2.0 * long_units, std::move(e), Key{} << 'D' << g << strikes[k].micros()));
            m.integer.push_back(false);
            m.column.push_back({Model::Column::slope, h});
        }
        }
        m.group.push_back(std::move(gc));

        struct TypeRows {
            int balance = -1;
            std::vector<std::pair<Date, int>> suffix;
        };
        std::map<OptionType, TypeRows> rows;
        for (OptionType t : {OptionType::call, OptionType::put}) {
            bool any = false;
            std::optional<Date> earliest_long;
            std::set<Date> short_expiries;
            double long_units = 0;
            for (int i : candidates)
                if (p.options[i].option.type == t) {
                    any = true;
                    const Date e = p.options[i].option.expiry;
                    if (p.options[i].quantity > 0) {
                        earliest_long = earliest_long ? std::min(*earliest_long, e) : e;
                        long_units += static_cast<double>(leg(i, cap[i]).units());
                    } else {
                        short_expiries.insert(e);
                    }
                }
            if (!any) continue;
            TypeRows& tr = rows[t];
            tr.balance = row(0, 0, Key{} << 'B' << g << static_cast<int>(t));
            // Only short expirations strictly after the earliest long need suffix rows
            // (docs/proofs.md, Item 4); earlier and long-only dates are implied.
            if (suffix_rows && earliest_long)
                for (Date d : short_expiries)
                    if (d > *earliest_long)
                        tr.suffix.push_back({d, row(0, long_units, Key{} << 'U' << g << static_cast<int>(t) << d.year << d.month << d.day)});
        }

        for (std::size_t c = 0; c < candidates.size(); ++c) {
            const int i = candidates[c];
            const OptionLeg& o = p.options[i];
            OptionLeg one = leg(i, 1);
            double units = static_cast<double>(one.units());
            std::vector<Lp::Entry> e = {{m.capacity_row[i], 1.0}};
            if (walk) {
                if (v0[c] != 0) e.push_back({p_row[0], -v0[c]});
                const int at = static_cast<int>(std::lower_bound(strikes.begin(), strikes.end(), o.option.strike) - strikes.begin());
                if (at + 1 < S) e.push_back({d_row[at], -units});
            } else {
                for (int k = 0; k < S; ++k)
                    if (const double v = value_at(one, strikes[k]); v != 0) e.push_back({loss_row[k], v});
            }
            const TypeRows& tr = rows[o.option.type];
            e.push_back({tr.balance, units});
            for (auto [d, row] : tr.suffix)
                if (o.option.expiry >= d) e.push_back({row, units});
            // Shorts in the group leave their standalone requirement for the group's loss.
            // Longs are paid in full, which costs a long beyond nine months its loan value (Q3).
            Money cost = o.quantity > 0 ? market_value(one) - unit[i] : -unit[i];
            const int j = column(dollars(cost), 0, static_cast<double>(cap[i]), std::move(e), Key{} << 'm' << g << series(i));
            m.integer.push_back(true);
            m.column.push_back({Model::Column::member, h, i});
            m.member_worst.resize(j + 1, 0.0);
            m.member_best.resize(j + 1, 0.0);
            m.member_worst[j] = worst[c];
            m.member_best[j] = best[c];
        }
        aggregates(candidates, g);
    }

    // With mixed deliverables (100, 150 and 10 shares, or lots of them) the balance rows have
    // unequal coefficients, and whole-lot balance needs congruences the LP cannot see. A
    // type's balance is the sum over share sizes u of u·N_u = 0, N_u being the net lots
    // (long less short) of that size, so u·N_u ≡ 0 modulo g, the gcd of the other sizes:
    // N_u is a multiple of k_u = g / gcd(u, g). Against 100-share calls, net 150-share calls
    // come in pairs, and against 150-share calls net 100-share calls come in threes.
    // Branching on single members reaches such an infeasibility only at the bottom of deep
    // subtrees, so each size gets an integer column M_u with N_u = k_u·M_u, branched on
    // first. The congruence holds for every whole-lot solution, so no solution is lost.
    // (A full lattice basis of the balance row, which makes every integer choice balance,
    // was tried and was 2.8 times slower on the 1,000-case test: its columns are dense.)
    void aggregates(const std::vector<int>& candidates, std::int64_t group_key) {
        const int first = static_cast<int>(m.column.size()) - static_cast<int>(candidates.size());
        for (OptionType t : {OptionType::call, OptionType::put}) {
            std::map<std::int64_t, std::vector<std::pair<int, double>>> by;  // |units| -> (member column, ±1)
            for (std::size_t c = 0; c < candidates.size(); ++c) {
                const int i = candidates[c];
                if (p.options[i].option.type != t) continue;
                by[std::llabs(leg(i, 1).units())].push_back({first + static_cast<int>(c), p.options[i].quantity > 0 ? 1.0 : -1.0});
            }
            if (by.size() < 2) continue;
            for (const auto& [u, cols] : by) {
                std::int64_t g = 0;
                for (const auto& other : by)
                    if (other.first != u) g = std::gcd(g, other.first);
                const std::int64_t k = g / std::gcd(u, g);
                if (k == 1 && cols.size() < 2) continue;  // a lone member is already an integer column
                int row = this->row(0, 0, Key{} << 'A' << group_key << static_cast<int>(t) << u);
                double lo = 0, up = 0;
                for (auto [col, sign] : cols) {
                    m.lp.columns[col].push_back({row, sign});
                    (sign > 0 ? up : lo) += sign * m.lp.col_up[col];
                }
                const double kd = static_cast<double>(k);
                column(0, std::ceil(lo / kd), std::floor(up / kd), {{row, -kd}}, Key{} << 'M' << group_key << static_cast<int>(t) << u);
                m.integer.push_back(true);
                m.column.push_back({Model::Column::aggregate, m.groups - 1});
            }
        }
    }

    // Spec §3.1 item 2: one group per (style, listing) class under the pairwise reading; one
    // per cut date under nearest_long; one per expiration under same_expiry, and for
    // European classes when European calendars are disallowed.
    void groups() {
        std::map<std::pair<Style, Listing>, std::vector<int>> classes;
        for (int i = 0; i < n; ++i) classes[{p.options[i].option.style, p.options[i].option.listing}].push_back(i);
        for (const auto& [cls, members] : classes) {
            ExpiryRule rule = r.expiry_rule;
            if (cls.first == Style::european && r.european_calendars == EuropeanCalendars::disallowed)
                rule = ExpiryRule::same_expiry;
            const std::int64_t g = Key{} << 'g' << static_cast<int>(cls.first) << static_cast<int>(cls.second) << static_cast<int>(rule);
            if (rule == ExpiryRule::pairwise) {
                group(members, true, g);
                continue;
            }
            std::set<Date> expiries;
            for (int i : members) expiries.insert(p.options[i].option.expiry);
            for (Date d : expiries) {
                std::vector<int> c;
                for (int i : members) {
                    Date e = p.options[i].option.expiry;
                    bool in = rule == ExpiryRule::same_expiry ? e == d : (p.options[i].quantity < 0 ? e <= d : e >= d);
                    if (in) c.push_back(i);
                }
                group(c, false, Key{} << g << d.year << d.month << d.day);
            }
        }
    }
};

}  // namespace

Model build_model(const Portfolio& p, const RuleSet& r, const SolveOptions& o) {
    if (o.lots_per_contract < 1) throw std::invalid_argument("lots per contract must be at least 1");
    Builder b(p, r, o.lots_per_contract, o.compact_straddle_pairs, o.straddles, o.straddle_chain_shorts,
              static_cast<double>(o.strike_walk_entries));
    b.capacities();
    b.templates();
    b.long_boxes();
    b.groups();
    for (const auto& c : b.m.column) b.m.priority.push_back(c.kind == Model::Column::aggregate ? 1 : 0);
    b.drop_single_capacity_rows();
    return std::move(b.m);
}

Solution read_solution(const Model& m, const Portfolio& p, const std::vector<double>& x) {
    Solution s;
    s.lots_per_contract = m.lots_per_contract;
    const int n = static_cast<int>(p.options.size());
    std::vector<std::int64_t> used(n + 1, 0);
    std::vector<std::vector<StructureLeg>> spreads(m.groups);
    struct Lots {
        int rank;
        bool cheap;
        int position;
        std::int64_t lots;
    };
    std::vector<std::vector<Lots>> straddle_lots(m.straddle_classes);
    for (int j = 0; j < m.lp.cols(); ++j) {
        const auto& c = m.column[j];
        if (c.kind == Model::Column::loss || c.kind == Model::Column::aggregate ||
            c.kind == Model::Column::straddle_balance || c.kind == Model::Column::payoff || c.kind == Model::Column::slope)
            continue;
        if (c.kind == Model::Column::straddle_cheap || c.kind == Model::Column::straddle_expensive) {
            std::int64_t v = std::llround(x[j]);
            if (std::fabs(x[j] - static_cast<double>(v)) > 1e-6) throw std::logic_error("solution is not on the grid");
            if (v > 0) straddle_lots[c.index].push_back({c.rank, c.kind == Model::Column::straddle_cheap, c.position, v});
            continue;
        }
        std::int64_t v = std::llround(x[j]);
        if (std::fabs(x[j] - static_cast<double>(v)) > 1e-6) throw std::logic_error("solution is not on the grid");
        if (v <= 0) continue;
        if (c.kind == Model::Column::member) {
            spreads[c.index].push_back({c.position, v});
            used[c.position] += v;
            continue;
        }
        Structure st;
        st.kind = m.templates[c.index].kind;
        for (auto l : m.templates[c.index].legs) {
            l.quantity *= v;
            used[l.position == stock_position ? n : l.position] += l.quantity;
            st.legs.push_back(l);
        }
        s.structures.push_back(std::move(st));
    }
    for (auto& legs : spreads)
        if (!legs.empty()) s.structures.push_back({StructureKind::spread, std::move(legs), {}});
    // Straddles: match cheap lots to dear lots of the other type ranked above them, dearest
    // cheap lots first. Each cheap lot's candidates contain those of every dearer cheap lot,
    // so taking any candidate never blocks a later one, and the suffix rows guarantee one.
    for (auto& lots : straddle_lots) {
        std::sort(lots.begin(), lots.end(), [](const Lots& a, const Lots& b) { return a.rank > b.rank; });
        for (int cheap_type : {1, 0}) {
            std::vector<Lots*> pool;  // dear lots of the other type seen so far (ranked higher)
            for (auto& l : lots) {
                const bool put = p.options[l.position].option.type == OptionType::put;
                if (!l.cheap && put != (cheap_type == 1)) {
                    pool.push_back(&l);
                    continue;
                }
                if (!l.cheap || put != (cheap_type == 1)) continue;
                std::int64_t need = l.lots;
                while (need > 0) {
                    while (!pool.empty() && pool.back()->lots == 0) pool.pop_back();
                    if (pool.empty()) throw std::logic_error("straddle lots do not match");
                    Lots& d = *pool.back();
                    const std::int64_t q = std::min(need, d.lots);
                    const int put_pos = put ? l.position : d.position, call_pos = put ? d.position : l.position;
                    s.structures.push_back({StructureKind::straddle, {{put_pos, q}, {call_pos, q}}, {}});
                    for (int pos : {put_pos, call_pos}) used[pos] += q;
                    need -= q;
                    d.lots -= q;
                }
            }
            for (auto* d : pool)
                if (d->lots != 0) throw std::logic_error("straddle lots do not match");
        }
    }
    for (int i = 0; i <= n; ++i) {
        std::int64_t cap = i < n ? std::llabs(p.options[i].quantity) * m.lots_per_contract : std::llabs(p.stock.shares);
        if (used[i] > cap) throw std::logic_error("solution uses more than a position holds");
        if (used[i] < cap) s.residuals.push_back({{i < n ? i : stock_position, cap - used[i]}, {}});
    }
    return s;
}

namespace {

// solve() on a built model. simplex, if given, is built on a model with m's matrix and
// costs and holds m's bounds; the search starts from its basis. start, if given, is a
// feasible integer point of m. x receives the model's assignment.
// carried, if given, is a valid pairing of p priced by the checker (a Book's previous pairing
// carried over the order): its total is a cutoff, the dives get a pivot budget, and if the
// search finds nothing better, carried is the answer.
Solution solve_model(const Portfolio& p, const RuleSet& r, const SolveOptions& o, const Model& m, DualSimplex* simplex,
                     const std::vector<double>* start, std::vector<double>* x, const std::vector<double>* guide = nullptr,
                     const Solution* carried = nullptr, LpSolution* root_lp = nullptr, bool batch_warm = false) {
    // Integer assignments cost whole micro-dollars, so a node that cannot beat the
    // incumbent by half of one cannot beat it at all; the relative term absorbs LP rounding.
    double scale = std::fabs(dollars(m.constant));
    MipOptions mo;
    mo.abs_tol = 0.5e-6 + 1e-12 * scale;
    mo.rel_gap = o.rel_gap;
    mo.offset = dollars(m.constant);
    mo.node_limit = o.node_limit;
    if (start) mo.start = *start;
    else mo.start.assign(m.lp.cols(), 0.0);  // everything standalone is always feasible
    mo.priority = m.priority;
    mo.root_basis = o.warm_start;
    mo.root_norms = batch_warm;
    if (guide) {
        mo.guide = *guide;
        for (double& v : mo.guide) v = std::round(v);  // only integer columns read it
    }
    if (carried) {
        mo.cutoff = dollars(carried->total) - dollars(m.constant);
        mo.dive_pivot_limit = o.dive_pivot_limit;
    }
    MipSolution mip = simplex ? branch_and_bound(*simplex, m.lp, m.integer, mo) : branch_and_bound(m.lp, m.integer, mo);
    if (mip.status != MipStatus::optimal && mip.status != MipStatus::node_limit)
        throw std::runtime_error(std::string("the subproblem did not solve: ") + status_name(mip.status));

    Solution s;
    if (mip.x.empty() && carried && m.lp.cols() > 0) {
        // Nothing beat the carried pairing; the model holds no assignment for it.
        s = *carried;
        s.shadow_options.clear();
        s.all_standalone = Money{};
        mip.objective = dollars(s.total) - dollars(m.constant);
    } else {
        s = read_solution(m, p, mip.x);
        s.total = check_solution(p, r, s);
    }
    for (const auto& l : p.options) s.all_standalone += separate({l}, p.market, r).total();
    if (p.stock.shares != 0) s.all_standalone += stock(p.stock, r).total();

    const double constant = dollars(m.constant);
    s.lp_objective = constant + mip.objective;
    s.lp_bound = constant + mip.root.objective;
    double total = dollars(s.total);
    // The model prices a group at its maximum loss; Phase 1 prices a spread at the lesser
    // of that and its shorts' uncovered requirement (R2). They agree wherever pairing pays,
    // so always at the optimum, but an assignment accepted within the gap can hold a group
    // that Phase 1 prices lower. The checker's total is the one reported; the model's can
    // never be below it.
    if (total > s.lp_objective + 1e-9 * std::max(1.0, std::fabs(total)) ||
        (o.rel_gap == 0 && mip.status == MipStatus::optimal &&
         s.lp_objective - total > 1e-9 * std::max(1.0, std::fabs(total))))
        throw std::logic_error("the model's objective " + std::to_string(s.lp_objective) +
                               " disagrees with the checker's total " + std::to_string(total));
    s.gap = total > 0 ? (total - s.lp_bound) / total : 0;
    s.status = mip.status;
    s.bound = std::max(s.lp_bound, constant + mip.bound);
    s.proven_gap = total > 0 ? std::max(0.0, (total - s.bound) / total) : 0;

    s.lp_integral = true;
    for (int j = 0; j < m.lp.cols(); ++j)
        if (m.integer[j] && std::fabs(mip.root.x[j] - std::round(mip.root.x[j])) > 1e-6) s.lp_integral = false;

    // ∂total/∂cap is the unit's standalone cost (it enters the constant) plus the capacity
    // row's dual when the row is held at its upper bound; otherwise extra units would stay
    // standalone.
    auto shadow = [&](int position, Money unit) {
        int row = m.capacity_row[position];
        double d = 0;
        if (row >= 0) d = mip.root.basis.state[m.lp.cols() + row] == 2 ? mip.root.row_dual[row] : 0.0;
        else if (int j = m.capacity_column[position]; j >= 0 && mip.root.basis.state[j] == 2)
            d = mip.root.reduced_cost[j];
        return dollars(unit) + d;
    };
    const int n = static_cast<int>(p.options.size());
    for (int i = 0; i < n; ++i) {
        Money unit = separate({lot_leg(p.options[i], 1, o.lots_per_contract)}, p.market, r).total();
        s.shadow_options.push_back(shadow(i, unit) * static_cast<double>(o.lots_per_contract));
    }
    if (p.stock.shares != 0) s.shadow_stock = shadow(n, stock({p.stock.shares < 0 ? -1 : 1, p.stock.price}, r).total());

    s.rows = m.lp.rows();
    s.columns = m.lp.cols();
    s.nodes = mip.nodes;
    s.iterations = mip.iterations;
    s.root_iterations = mip.root.iterations;
    s.root_basis = std::move(mip.root.basis);
    if (root_lp) *root_lp = std::move(mip.root);
    if (x) *x = std::move(mip.x);
    return s;
}

// The same matrix and costs: then one model's basis and inverse serve the other.
bool same_shape(const Lp& a, const Lp& b) {
    if (a.rows() != b.rows() || a.cols() != b.cols() || a.cost != b.cost) return false;
    for (int j = 0; j < a.cols(); ++j) {
        const auto &x = a.columns[j], &y = b.columns[j];
        if (x.size() != y.size()) return false;
        for (std::size_t k = 0; k < x.size(); ++k)
            if (x[k].row != y[k].row || x[k].value != y[k].value) return false;
    }
    return true;
}

bool feasible(const Lp& lp, const std::vector<double>& x) {
    if (static_cast<int>(x.size()) != lp.cols()) return false;
    std::vector<double> activity(lp.rows(), 0.0);
    for (int j = 0; j < lp.cols(); ++j) {
        if (x[j] < lp.col_lo[j] - 1e-9 || x[j] > lp.col_up[j] + 1e-9) return false;
        for (const auto& e : lp.columns[j]) activity[e.row] += e.value * x[j];
    }
    for (int i = 0; i < lp.rows(); ++i) {
        const double tol = 1e-9 * (1 + std::fabs(activity[i]));
        if (activity[i] < lp.row_lo[i] - tol || activity[i] > lp.row_up[i] + tol) return false;
    }
    return true;
}

bool same_series(const Option& a, const Option& b) {
    return a.underlying == b.underlying && a.type == b.type && a.strike == b.strike && a.expiry == b.expiry &&
           a.style == b.style && a.listing == b.listing && a.deliverable == b.deliverable && a.product == b.product;
}

// A basis for `to` from a basis of `from`, matching rows and columns by key: each keeps its
// state, new columns sit at the bound their cost makes dual feasible (as in the slack
// basis), and new rows' logicals are basic. The basic count is then made the row count:
// surplus logicals, then surplus columns, become nonbasic; a shortfall is made up with
// logicals, first of the rows that basic columns of `from` missing from `to` touched,
// since those are the rows that lost their basic variable. (Any logicals left the dual
// simplex up to 3,000 pivots from the optimum after a close; those rows' take it a few.)
// refactor() repairs any singularity left. Every variable is boxed, so the dual
// simplex restores dual feasibility by bound flips.
LpBasis map_basis(const Model& from, const LpBasis& b, const Model& to) {
    const int n0 = from.lp.cols(), n1 = to.lp.cols(), m1 = to.lp.rows();
    std::unordered_map<std::uint64_t, int> col, row;
    for (int j = 0; j < n0; ++j) col.emplace(from.col_key[j], j);
    for (int i = 0; i < from.lp.rows(); ++i) row.emplace(from.row_key[i], i);
    LpBasis out;
    out.state.assign(n1 + m1, 1);
    std::vector<int> basic_cols, basic_logicals;
    for (int j = 0; j < n1; ++j) {
        auto it = col.find(to.col_key[j]);
        signed char st = it != col.end() ? b.state[it->second] : (to.lp.cost[j] >= 0 ? 1 : 2);
        out.state[j] = st;
        if (st == 0) basic_cols.push_back(j);
    }
    // A new equality row takes as its basic variable a new continuous column in it, where
    // there is one, rather than its own logical: a straddle class's running balance gains a row and
    // a column for each new short, and with the logical basic instead the chain was cut,
    // the duals above the cut changed, and on a 5,000-series book 1,705 columns came out
    // dual infeasible (943 pivots to repair, against a handful).
    std::vector<char> new_row(m1, 0);
    // Only equality rows: an inequality row's logical is a natural basic variable (a loss
    // row with room), an equality row's is fixed at zero.
    for (int i = 0; i < m1; ++i) new_row[i] = !row.count(to.row_key[i]) && to.lp.row_lo[i] == to.lp.row_up[i];
    std::vector<char> paired(m1, 0);
    for (int j = 0; j < n1; ++j) {
        if (to.integer[j] || col.count(to.col_key[j]) || out.state[j] == 0) continue;
        for (const auto& e : to.lp.columns[j])
            if (new_row[e.row] && !paired[e.row]) {
                paired[e.row] = 1;
                out.state[j] = 0;
                basic_cols.push_back(j);
                break;
            }
    }
    for (int i = 0; i < m1; ++i) {
        auto it = row.find(to.row_key[i]);
        signed char st = it != row.end() ? b.state[n0 + it->second] : (paired[i] ? 1 : 0);
        out.state[n1 + i] = st;
        if (st == 0) basic_logicals.push_back(n1 + i);
    }
    while (static_cast<int>(basic_cols.size() + basic_logicals.size()) > m1) {
        int v;
        if (!basic_logicals.empty()) {
            v = basic_logicals.back();
            basic_logicals.pop_back();
        } else {
            v = basic_cols.back();
            basic_cols.pop_back();
        }
        out.state[v] = 1;
    }
    std::vector<int> lost;  // rows of `to` that a dropped basic column of `from` touched
    {
        std::unordered_map<std::uint64_t, int> to_row, to_col;
        for (int i = 0; i < m1; ++i) to_row.emplace(to.row_key[i], i);
        for (int j = 0; j < n1; ++j) to_col.emplace(to.col_key[j], j);
        for (int j = 0; j < n0; ++j) {
            if (b.state[j] != 0 || to_col.count(from.col_key[j])) continue;
            for (const auto& e : from.lp.columns[j])
                if (auto it = to_row.find(from.row_key[e.row]); it != to_row.end()) lost.push_back(it->second);
        }
    }
    auto add_logical = [&](int i) {
        if (static_cast<int>(basic_cols.size() + basic_logicals.size()) >= m1 || out.state[n1 + i] == 0) return;
        out.state[n1 + i] = 0;
        basic_logicals.push_back(n1 + i);
    };
    for (int i : lost) add_logical(i);
    for (int i = 0; i < m1; ++i) add_logical(i);
    for (int v : basic_cols) out.state[v] = 0;
    for (int v : basic_logicals) out.state[v] = 0;
    out.head = basic_cols;
    out.head.insert(out.head.end(), basic_logicals.begin(), basic_logicals.end());
    return out;
}

// The book's assignment carried to another model by column key; new columns are 0.
std::vector<double> map_assignment(const Model& from, const std::vector<double>& x, const Model& to) {
    std::unordered_map<std::uint64_t, int> col;
    for (int j = 0; j < from.lp.cols(); ++j) col.emplace(from.col_key[j], j);
    std::vector<double> y(to.lp.cols(), 0.0);
    for (int j = 0; j < to.lp.cols(); ++j)
        if (auto it = col.find(to.col_key[j]); it != col.end()) y[j] = x[it->second];
    return y;
}

}  // namespace

Portfolio canonical(const Portfolio& p, std::vector<int>* original) {
    std::vector<int> order(p.options.size());
    std::iota(order.begin(), order.end(), 0);
    auto key = [&](int i) {
        const Option& o = p.options[i].option;
        return std::make_tuple(std::cref(o.underlying), static_cast<int>(o.product), static_cast<int>(o.type), o.expiry,
                               o.strike, o.deliverable, static_cast<int>(o.style), static_cast<int>(o.listing),
                               p.options[i].quantity, p.options[i].value);
    };
    std::stable_sort(order.begin(), order.end(), [&](int a, int b) { return key(a) < key(b); });
    Portfolio q = p;
    for (std::size_t k = 0; k < order.size(); ++k) q.options[k] = p.options[order[k]];
    if (original) *original = std::move(order);
    return q;
}

// The model's column and row order, the simplex's pivots and so which of several
// near-optimal pairings branch-and-bound returns all follow the order of the positions.
// Solving in canonical order makes the answer a function of the positions alone; it is
// then reported in the caller's order.
Solution solve(const Portfolio& p, const RuleSet& r, const SolveOptions& o) {
    std::vector<int> original;
    const Portfolio q = canonical(p, &original);
    Model m = build_model(q, r, o);
    Solution s = solve_model(q, r, o, m, nullptr, nullptr, nullptr, nullptr, nullptr, nullptr, true);
    bool identity = true;
    for (std::size_t k = 0; k < original.size(); ++k) identity &= original[k] == static_cast<int>(k);
    if (identity) return s;
    auto back = [&](int& position) {
        if (position != stock_position) position = original[position];
    };
    for (auto& st : s.structures)
        for (auto& l : st.legs) back(l.position);
    for (auto& res : s.residuals) back(res.leg.position);
    std::vector<double> shadow(s.shadow_options.size());
    for (std::size_t k = 0; k < original.size(); ++k) shadow[original[k]] = s.shadow_options[k];
    s.shadow_options = std::move(shadow);
    return s;
}

Book::Book(Portfolio p, RuleSet r, SolveOptions o) : r_(std::move(r)), o_(std::move(o)) { reset(std::move(p)); }

void Book::reset(Portfolio p) {
    p_ = canonical(p, nullptr);
    model_ = std::make_unique<Model>(build_model(p_, r_, o_));
    simplex_ = std::make_unique<DualSimplex>(model_->lp);
    SolveOptions cold = o_;
    cold.warm_start = {};
    LpSolution root_lp;
    s_ = solve_model(p_, r_, cold, *model_, simplex_.get(), nullptr, &x_, nullptr, nullptr, &root_lp);
    root_row_dual_ = std::move(root_lp.row_dual);
    root_reduced_cost_ = std::move(root_lp.reduced_cost);
    index_model();
}

Book::~Book() = default;

void Book::index_model() {
    const Model& m = *model_;
    const Lp& lp = m.lp;
    const int n = static_cast<int>(p_.options.size());
    std::vector<int> position_of_row(lp.rows(), -1);
    for (int i = 0; i <= n; ++i)
        if (m.capacity_row[i] >= 0) position_of_row[m.capacity_row[i]] = i;
    uses_.assign(n + 1, {});
    loss_column_.assign(m.groups, -1);
    row_role_.assign(lp.rows(), 0);
    aggregate_of_.assign(lp.rows(), -1);
    for (int j = 0; j < lp.cols(); ++j) {
        const auto& c = m.column[j];
        if (c.kind == Model::Column::loss) loss_column_[c.index] = j;
        if (c.kind == Model::Column::aggregate)
            for (const auto& e : lp.columns[j]) {
                row_role_[e.row] = 2;
                aggregate_of_[e.row] = j;
            }
        bool added = false;
        for (const auto& e : lp.columns[j])
            if (position_of_row[e.row] >= 0) {
                uses_[position_of_row[e.row]].push_back(j);
                added = true;
            }
        if (!added && c.kind == Model::Column::member) uses_[c.position].push_back(j);
    }
    for (int i = 0; i <= n; ++i)
        if (m.capacity_row[i] < 0 && m.capacity_column[i] >= 0 &&
            std::find(uses_[i].begin(), uses_[i].end(), m.capacity_column[i]) == uses_[i].end())
            uses_[i].push_back(m.capacity_column[i]);
    unit_standalone_.resize(n);
    for (int i = 0; i < n; ++i)
        unit_standalone_[i] = separate({lot_leg(p_.options[i], 1, m.lots_per_contract)}, p_.market, r_).total();
    residual_lots_.assign(n, 0);
    residual_cost_.assign(n, Money{});
    for (const auto& res : s_.residuals) {
        if (res.leg.position >= 0 && res.leg.position < n) {
            residual_lots_[res.leg.position] += res.leg.quantity;
            residual_cost_[res.leg.position] += res.requirement.total();
        }
    }
}

// A resize changes one position's capacity, and with it only the bounds that build_model
// derives from it: the capacity row (or column), the upper bounds of the columns that use
// the position, its groups' loss column and loss rows, the suffix rows it enters, and the
// share-size aggregates over it. Updating those in place skips rebuilding the model (5.8 ms
// at 1,000 series) and comparing its shape. Suffix rows the position does not enter keep
// their old bound, which stays valid (it is implied by the members). Every bound is put
// back afterwards.
Solution Book::price_resize(int i, std::int64_t quantity) {
    Model& m = *model_;
    Lp& lp = m.lp;
    const std::int64_t lots = m.lots_per_contract;
    const OptionLeg& pos = p_.options[i];
    const double old_cap = static_cast<double>(std::llabs(pos.quantity) * lots);
    const double new_cap = static_cast<double>(std::llabs(quantity) * lots);
    const double delta = new_cap - old_cap;
    Portfolio q = p_;
    q.options[i].quantity = quantity;
    auto cap = [&](int position) {
        return position == stock_position ? static_cast<double>(std::llabs(q.stock.shares))
                                          : static_cast<double>(std::llabs(q.options[position].quantity) * lots);
    };
    struct Saved {
        bool row;
        int index;
        double lo, up;
    };
    std::vector<Saved> saved;
    auto set_col = [&](int j, double lo, double up) {
        saved.push_back({false, j, lp.col_lo[j], lp.col_up[j]});
        lp.col_lo[j] = lo;
        lp.col_up[j] = up;
        simplex_->set_bounds(j, lo, up);
    };
    auto set_row_up = [&](int r, double up) {
        saved.push_back({true, r, lp.row_lo[r], lp.row_up[r]});
        lp.row_up[r] = up;
        simplex_->set_bounds(lp.cols() + r, lp.row_lo[r], up);
    };
    if (m.capacity_row[i] >= 0) set_row_up(m.capacity_row[i], new_cap);
    std::vector<int> aggregates;
    for (int j : uses_[i]) {
        const auto& c = m.column[j];
        switch (c.kind) {
            case Model::Column::template_unit: {
                double ub = lp_infinity;
                for (const auto& l : m.templates[c.index].legs) ub = std::min(ub, cap(l.position) / static_cast<double>(l.quantity));
                set_col(j, lp.col_lo[j], ub);
                break;
            }
            case Model::Column::member: {
                set_col(j, lp.col_lo[j], new_cap);
                // The group's loss and payoff bounds move with this member's extremes, its
                // running-unit bounds with its units. Payoff and slope carry 2x slack so
                // typical resizes skip updating thousands of implied bounds.
                const Model::Group& gc = m.group[c.index];
                const double t_delta = -m.member_worst[j] * delta, b_delta = m.member_best[j] * delta;
                set_col(gc.loss, lp.col_lo[gc.loss], lp.col_up[gc.loss] + t_delta);
                const double req_p_lo = -(gc.t_up + t_delta), req_p_up = gc.best_sum + b_delta;
                for (int pc : gc.payoff)
                    if (req_p_lo < lp.col_lo[pc] || req_p_up > lp.col_up[pc])
                        set_col(pc, std::min(lp.col_lo[pc], 2.0 * req_p_lo), std::max(lp.col_up[pc], 2.0 * req_p_up));
                const double u_delta = static_cast<double>(std::llabs(lot_leg(pos, 1, lots).units())) * delta;
                const double req_d_lo = -(gc.short_units + (pos.quantity < 0 ? u_delta : 0));
                const double req_d_up = gc.long_units + (pos.quantity > 0 ? u_delta : 0);
                for (int dc : gc.slope)
                    if (req_d_lo < lp.col_lo[dc] || req_d_up > lp.col_up[dc])
                        set_col(dc, std::min(lp.col_lo[dc], 2.0 * req_d_lo), std::max(lp.col_up[dc], 2.0 * req_d_up));
                for (const auto& e : lp.columns[j]) {
                    if (row_role_[e.row] == 2) aggregates.push_back(aggregate_of_[e.row]);
                    // Suffix rows: bounded by the long units, with this member's coefficient.
                    if (row_role_[e.row] == 0 && pos.quantity > 0 && e.row != m.capacity_row[i] && lp.row_lo[e.row] == 0 &&
                        lp.row_up[e.row] > 0 && std::isfinite(lp.row_up[e.row]))
                        set_row_up(e.row, lp.row_up[e.row] + e.value * delta);
                }
                break;
            }
            default:  // straddle sides, or the position's only column
                set_col(j, lp.col_lo[j], new_cap);
        }
    }
    for (int a : aggregates) {
        const auto& e = lp.columns[a].front();
        double lo = 0, up = 0;
        for (int j = 0; j < lp.cols(); ++j) {
            if (j == a) continue;
            for (const auto& f : lp.columns[j])
                if (f.row == e.row) (f.value > 0 ? up : lo) += f.value * lp.col_up[j];
        }
        const double k = -e.value;
        set_col(a, std::ceil(lo / k), std::floor(up / k));
    }
    const Money unit = separate({lot_leg(pos, 1, lots)}, p_.market, r_).total();
    const Money old_constant = m.constant;
    m.constant += unit * static_cast<std::int64_t>(delta);

    std::vector<double> x;
    const bool fits = feasible(lp, x_);
    Solution s = run(q, m, simplex_.get(), fits ? &x_ : nullptr, &x, &x_, {});
    {
        for (auto it = saved.rbegin(); it != saved.rend(); ++it) {
            if (it->row) {
                lp.row_up[it->index] = it->up;
                simplex_->set_bounds(lp.cols() + it->index, it->lo, it->up);
            } else {
                lp.col_lo[it->index] = it->lo;
                lp.col_up[it->index] = it->up;
                simplex_->set_bounds(it->index, it->lo, it->up);
            }
        }
        m.constant = old_constant;
    }
    return s;
}

namespace {

// q after the order fills: a held series changes size and takes the order's mark (and
// goes when it reaches 0); a new series is appended.
Portfolio apply_order(Portfolio q, const OptionLeg& order) {
    auto it = std::find_if(q.options.begin(), q.options.end(),
                           [&](const OptionLeg& l) { return same_series(l.option, order.option); });
    if (it == q.options.end()) {
        if (order.quantity != 0) q.options.push_back(order);
    } else {
        it->quantity += order.quantity;
        it->value = order.value;
        if (it->quantity == 0) q.options.erase(it);
    }
    return q;
}

Portfolio apply_stock(Portfolio q, std::int64_t shares) {
    if (q.stock.shares == 0) q.stock.price = q.market.underlying;
    q.stock.shares += shares;
    return q;
}

}  // namespace

Portfolio Book::after(const OptionLeg& order) const { return apply_order(p_, order); }

Portfolio Book::after_stock(std::int64_t shares) const { return apply_stock(p_, shares); }

Book::Trial Book::price(Portfolio q) {
    Trial t;
    t.portfolio = std::move(q);
    t.model = std::make_unique<Model>(build_model(t.portfolio, r_, o_));
    SolveOptions so = o_;
    so.warm_start = {};
    if (same_shape(t.model->lp, model_->lp)) {
        // Only bounds moved: the book's simplex keeps its basis and inverse, and the book's
        // pairing, where it still fits, is the first incumbent.
        const Lp& lp = t.model->lp;
        for (int j = 0; j < lp.cols(); ++j) simplex_->set_bounds(j, lp.col_lo[j], lp.col_up[j]);
        for (int i = 0; i < lp.rows(); ++i) simplex_->set_bounds(lp.cols() + i, lp.row_lo[i], lp.row_up[i]);
        const bool fits = feasible(lp, x_);
        t.solution = run(t.portfolio, *t.model, simplex_.get(), fits ? &x_ : nullptr, &t.x, &x_, {});
        t.shape_kept = true;
    } else {
        // A new model: it starts from the book's root basis and pairing, matched by key.
        so.warm_start = map_basis(*model_, s_.root_basis, *t.model);
        std::vector<double> start = map_assignment(*model_, x_, *t.model);
        const bool fits = feasible(t.model->lp, start);
        t.solution = run(t.portfolio, *t.model, nullptr, fits ? &start : nullptr, &t.x, &start, so.warm_start);
    }
    return t;
}

void Book::restore_bounds() {
    const Lp& lp = model_->lp;
    for (int j = 0; j < lp.cols(); ++j) simplex_->set_bounds(j, lp.col_lo[j], lp.col_up[j]);
    for (int i = 0; i < lp.rows(); ++i) simplex_->set_bounds(lp.cols() + i, lp.row_lo[i], lp.row_up[i]);
}

// A close is priced on the book's own model and simplex: every column that uses the
// position is held at 0, so the position stays standalone and interacts with nothing, and
// its standalone requirement then comes off. That equals pricing the book without it, and
// keeps the book's basis: through a new model, one close in 40 took 3,000 pivots (0.5 s)
// on a 1,000-series book.
Solution Book::price_close(int i) {
    Lp& lp = model_->lp;
    std::vector<std::pair<int, double>> held;  // column, its upper bound
    const int row = model_->capacity_row[i];
    for (int j = 0; j < lp.cols(); ++j) {
        bool uses = j == model_->capacity_column[i];
        if (row >= 0)
            for (const auto& e : lp.columns[j]) uses |= e.row == row;
        if (!uses || lp.col_up[j] == 0) continue;
        held.push_back({j, lp.col_up[j]});
        lp.col_up[j] = 0;
        simplex_->set_bounds(j, lp.col_lo[j], 0);
    }
    // The carried pairing is of the book without position i; here i stays, standalone.
    std::optional<Solution> carried_here;
    const Solution* carried_outer = carried_;
    if (carried_) {
        carried_here = *carried_;
        for (auto& st : carried_here->structures)
            for (auto& l : st.legs)
                if (l.position != stock_position && l.position >= i) ++l.position;
        for (auto& res : carried_here->residuals)
            if (res.leg.position != stock_position && res.leg.position >= i) ++res.leg.position;
        carried_here->residuals.push_back({{i, std::llabs(p_.options[i].quantity) * model_->lots_per_contract}, {}});
        carried_here->total = check_solution(p_, r_, *carried_here);
        carried_ = &*carried_here;
    }
    std::vector<double> x;
    Solution s = run(p_, *model_, simplex_.get(), nullptr, &x, &x_, {});
    carried_ = carried_outer;
    for (auto [j, up] : held) lp.col_up[j] = up;
    restore_bounds();
    if (lp_only_) {
        s.lp_bound -= static_cast<double>(separate({p_.options[i]}, p_.market, r_).total().micros()) / Money::per_dollar;
        return s;
    }

    auto it = std::find_if(s.residuals.begin(), s.residuals.end(), [&](const Residual& res) { return res.leg.position == i; });
    if (it == s.residuals.end()) throw std::logic_error("a closed position is not standalone");
    const Money standalone = it->requirement.total();
    s.residuals.erase(it);
    auto renumber = [&](int& position) {
        if (position > i) --position;
    };
    for (auto& st : s.structures)
        for (auto& l : st.legs) renumber(l.position);
    for (auto& res : s.residuals) renumber(res.leg.position);
    s.shadow_options.erase(s.shadow_options.begin() + i);
    s.total -= standalone;
    s.all_standalone -= standalone;
    const double d = static_cast<double>(standalone.micros()) / Money::per_dollar;
    s.lp_objective -= d;
    s.lp_bound -= d;
    s.bound -= d;
    const double total = static_cast<double>(s.total.micros()) / Money::per_dollar;
    s.gap = total > 0 ? (total - s.lp_bound) / total : 0;
    s.proven_gap = total > 0 ? std::max(0.0, (total - s.bound) / total) : 0;
    s.root_basis = {};  // the book's model, not the closed book's
    return s;
}

// solve_model for the Book's pricing paths, or, for bounds(), only the continuous
// relaxation, from the same start: a lower bound on the total in a few pivots. On the
// book's own simplex it then returns to the basis it started from.
Solution Book::run(const Portfolio& q, const Model& m, DualSimplex* simplex, const std::vector<double>* start,
                   std::vector<double>* x, const std::vector<double>* guide, const LpBasis& warm) {
    SolveOptions so = o_;
    so.warm_start = warm;
    std::optional<DualSimplex::Snapshot> back;
    if (simplex) back = simplex->save();
    if (!lp_only_) {
        Solution s = solve_model(q, r_, so, m, simplex, start, x, guide, carried_);
        if (back) simplex->restore(std::move(*back));
        return s;
    }
    std::optional<DualSimplex> local;
    if (!simplex) simplex = &local.emplace(m.lp);
    LpSolution lp = simplex->solve(back ? LpBasis{} : warm);
    if (lp.status == LpStatus::infeasible) {  // as in branch_and_bound's root: retry from the slack basis
        simplex->reset();
        lp = simplex->solve();
    }
    if (back) simplex->restore(std::move(*back));
    if (lp.status != LpStatus::optimal) throw std::runtime_error("the relaxation did not solve");
    Solution s;
    s.lp_bound = static_cast<double>(m.constant.micros()) / Money::per_dollar + lp.objective;
    s.root_iterations = lp.iterations;
    return s;
}

// The book's pairing carried over to the book after the order, priced by the checker:
// added lots stay standalone; removed lots come out of the position's standalone lots
// first, then out of the structures that use it, each broken up into standalone legs.
Solution Book::carry(const OptionLeg& order, const Portfolio& q, const Portfolio& p0, const Solution& s0) const {
    const std::int64_t lots = model_->lots_per_contract;
    const int n = static_cast<int>(p0.options.size());
    int i = n;  // the order's position in p0, or n for a new series
    for (int k = 0; k < n; ++k)
        if (same_series(p0.options[k].option, order.option)) i = k;
    const std::int64_t before = i < n ? std::llabs(p0.options[i].quantity) * lots : 0;
    const std::int64_t q_after = i < n ? p0.options[i].quantity + order.quantity : order.quantity;
    const bool flip = i < n && q_after != 0 && (q_after > 0) != (p0.options[i].quantity > 0);
    std::int64_t remove = flip ? before : std::max<std::int64_t>(0, before - std::llabs(q_after) * lots);
    const std::int64_t add = flip ? std::llabs(q_after) * lots : std::max<std::int64_t>(0, std::llabs(q_after) * lots - before);

    // O(1) incremental path when adding lots without changing an existing mark or removing
    // any paired lots: only that position's residual requirement changes.
    if (remove == 0 && (i == n || order.value == p0.options[i].value) &&
        (p0.options.empty() || order.option.underlying == p0.options.front().option.underlying) &&
        (order.quantity >= 0 || order.option.listing == Listing::listed)) {
        Solution s = s0;
        if (add > 0) {
            Residual* found = nullptr;
            for (auto& res : s.residuals)
                if (res.leg.position == i) {
                    found = &res;
                    break;
                }
            const Money old_req = found ? found->requirement.total() : Money{};
            const std::int64_t new_lots = (found ? found->leg.quantity : 0) + add;
            const Requirement req = separate({lot_leg(q.options[i], new_lots, lots)}, q.market, r_);
            if (found) {
                found->leg.quantity = new_lots;
                found->requirement = req;
            } else {
                s.residuals.push_back({{i, new_lots}, req});
            }
            s.total = s.total - old_req + req.total();
        }
        return s;
    }

    Solution s = s0;
    std::vector<std::int64_t> standalone(n + 1, 0);
    std::int64_t standalone_stock = 0;
    for (const auto& r : s.residuals) {
        if (r.leg.position == stock_position) standalone_stock += r.leg.quantity;
        else standalone[r.leg.position] += r.leg.quantity;
    }
    std::int64_t from_standalone = std::min(remove, standalone[i]);
    standalone[i] -= from_standalone;
    remove -= from_standalone;
    // A spread can usually give up the lots in place: with them go as many units of the
    // other side of the same type (longs expiring first, or shorts expiring last, which
    // keep the suffix condition best), all standalone, if the spread stays valid. Breaking
    // up the whole spread instead, on a large book often one spread of most positions, gave
    // an upper bound about 50% above the optimum for every reduction.
    auto trim = [&](Structure& st) {
        if (st.kind != StructureKind::spread) return false;
        auto self = std::find_if(st.legs.begin(), st.legs.end(), [&](const StructureLeg& l) { return l.position == i; });
        const std::int64_t take = std::min(remove, self->quantity);
        const OptionLeg& o = p0.options[i];
        const std::int64_t unit = std::llabs(lot_leg(o, 1, lots).units());
        std::int64_t need = take * unit;
        std::vector<StructureLeg> legs = st.legs;
        std::vector<std::pair<int, std::int64_t>> freed = {{i, take}};
        legs[self - st.legs.begin()].quantity -= take;
        std::vector<int> other;
        for (int k = 0; k < static_cast<int>(legs.size()); ++k) {
            const OptionLeg& c = p0.options[legs[k].position];
            if (legs[k].position != i && c.option.type == o.option.type && (c.quantity > 0) != (o.quantity > 0)) other.push_back(k);
        }
        std::sort(other.begin(), other.end(), [&](int a, int b) {
            const Date ea = p0.options[legs[a].position].option.expiry, eb = p0.options[legs[b].position].option.expiry;
            return o.quantity < 0 ? ea < eb : ea > eb;
        });
        for (int k : other) {
            if (need == 0) break;
            const std::int64_t u = std::llabs(lot_leg(p0.options[legs[k].position], 1, lots).units());
            if (need % u != 0) continue;
            const std::int64_t lots_here = std::min(legs[k].quantity, need / u);
            legs[k].quantity -= lots_here;
            need -= lots_here * u;
            freed.push_back({legs[k].position, lots_here});
        }
        if (need != 0) return false;
        std::erase_if(legs, [](const StructureLeg& l) { return l.quantity == 0; });
        std::vector<OptionLeg> ol;
        for (const auto& l : legs) ol.push_back(lot_leg(p0.options[l.position], l.quantity, lots));
        if (legs.empty() || !spread_validity(ol, r_).ok) return false;
        st.legs = std::move(legs);
        for (auto [k, q] : freed) standalone[k] += q;
        const std::int64_t back = std::min(remove, standalone[i]);
        standalone[i] -= back;
        remove -= back;
        return true;
    };
    std::vector<Structure> kept;
    for (auto& st : s.structures) {
        bool uses = false;
        for (const auto& l : st.legs) uses |= l.position == i;
        if (!uses || remove == 0) {
            kept.push_back(std::move(st));
            continue;
        }
        if (trim(st)) {
            kept.push_back(std::move(st));
            continue;
        }
        for (const auto& l : st.legs) {
            if (l.position == stock_position) standalone_stock += l.quantity;
            else standalone[l.position] += l.quantity;
        }
        const std::int64_t freed = std::min(remove, standalone[i]);
        standalone[i] -= freed;
        remove -= freed;
    }
    standalone[i] += add;
    s.structures = std::move(kept);
    // Renumber for q: a close removes position i; a new series is position n.
    const bool closed = i < n && q_after == 0;
    auto renumber = [&](int position) { return closed && position > i ? position - 1 : position; };
    for (auto& st : s.structures)
        for (auto& l : st.legs) l.position = renumber(l.position);
    s.residuals.clear();
    for (int k = 0; k <= n; ++k)
        if (standalone[k] > 0 && !(closed && k == i)) s.residuals.push_back({{renumber(k), standalone[k]}, {}});
    if (standalone_stock > 0) s.residuals.push_back({{stock_position, standalone_stock}, {}});
    s.total = check_solution(q, r_, s);
    return s;
}

Money Book::carry_upper(const OptionLeg& order) const {
    const std::int64_t lots = model_->lots_per_contract;
    const int n = static_cast<int>(p_.options.size());
    int i = n;
    for (int k = 0; k < n; ++k)
        if (same_series(p_.options[k].option, order.option)) {
            i = k;
            break;
        }
    if ((p_.options.empty() || order.option.underlying == p_.options.front().option.underlying) &&
        (order.quantity >= 0 || order.option.listing == Listing::listed)) {
        if (i == n) {
            if (order.quantity == 0) return s_.total;
            const std::int64_t add = std::llabs(order.quantity) * lots;
            return s_.total + separate({lot_leg(order, add, lots)}, p_.market, r_).total();
        }
        const std::int64_t q = p_.options[i].quantity, q_after = q + order.quantity;
        if (order.value == p_.options[i].value && q_after != 0 && (q_after > 0) == (q > 0) &&
            std::llabs(q_after) >= std::llabs(q)) {
            const std::int64_t add = (std::llabs(q_after) - std::llabs(q)) * lots;
            if (add == 0) return s_.total;
            const std::int64_t new_lots = residual_lots_[i] + add;
            return s_.total - residual_cost_[i] + separate({lot_leg(order, new_lots, lots)}, p_.market, r_).total();
        }
    }
    return carry(order, after(order), p_, s_).total;
}

std::optional<double> Book::fast_lower_bound(const OptionLeg& order) const {
    const int n = static_cast<int>(p_.options.size());
    if (n <= 1) return std::nullopt;
    const Model& m = *model_;
    const Lp& lp = m.lp;
    const int n_cols = lp.cols(), n_rows = lp.rows();
    if (static_cast<int>(root_row_dual_.size()) != n_rows || static_cast<int>(root_reduced_cost_.size()) != n_cols ||
        static_cast<int>(s_.root_basis.state.size()) != n_cols + n_rows)
        return std::nullopt;
    int i = -1;
    for (int k = 0; k < n; ++k)
        if (same_series(p_.options[k].option, order.option)) {
            i = k;
            break;
        }
    if (i < 0 || order.value != p_.options[i].value) return std::nullopt;
    const std::int64_t q = p_.options[i].quantity, q_after = q + order.quantity;
    if (q_after != 0 && (q_after > 0) != (q > 0)) return std::nullopt;

    const std::int64_t lots = m.lots_per_contract;
    if (q_after == 0) {
        double dual_delta = 0;
        for (int j : uses_[i]) {
            const signed char st = s_.root_basis.state[j];
            if (st == 2) dual_delta += root_reduced_cost_[j] * (-lp.col_up[j]);
            else if (st == 1 && lp.col_lo[j] > 0) return std::nullopt;
        }
        const double standalone = static_cast<double>(separate({p_.options[i]}, p_.market, r_).total().micros()) / Money::per_dollar;
        return s_.lp_bound + dual_delta - standalone;
    }

    const double old_cap = static_cast<double>(std::llabs(q) * lots);
    const double new_cap = static_cast<double>(std::llabs(q_after) * lots);
    const double delta = new_cap - old_cap;
    if (delta == 0) return s_.lp_bound;

    double dual_delta = 0;
    if (m.capacity_row[i] >= 0) {
        const int r = m.capacity_row[i];
        const signed char st = s_.root_basis.state[n_cols + r];
        if (st == 2) dual_delta += root_row_dual_[r] * delta;
        else if (st == 1 && delta < 0) return std::nullopt;
    }
    auto cap = [&](int position) {
        if (position == i) return new_cap;
        return position == stock_position ? static_cast<double>(std::llabs(p_.stock.shares))
                                          : static_cast<double>(std::llabs(p_.options[position].quantity) * lots);
    };
    for (int j : uses_[i]) {
        const auto& c = m.column[j];
        double new_ub = new_cap;
        if (c.kind == Model::Column::template_unit) {
            new_ub = lp_infinity;
            for (const auto& l : m.templates[c.index].legs)
                new_ub = std::min(new_ub, cap(l.position) / static_cast<double>(l.quantity));
        }
        if (s_.root_basis.state[j] == 2) dual_delta += root_reduced_cost_[j] * (new_ub - lp.col_up[j]);
        else if (s_.root_basis.state[j] == 1 && lp.col_lo[j] > 0) return std::nullopt;
        if (c.kind == Model::Column::member) {
            const Model::Group& gc = m.group[c.index];
            if (s_.root_basis.state[gc.loss] != 0 && s_.root_basis.state[gc.loss] != 1) return std::nullopt;
            for (int pc : gc.payoff)
                if (s_.root_basis.state[pc] != 0) return std::nullopt;
            for (int dc : gc.slope)
                if (s_.root_basis.state[dc] != 0) return std::nullopt;
            for (const auto& e : lp.columns[j]) {
                if (row_role_[e.row] == 2) return std::nullopt;
                if (row_role_[e.row] == 0 && q > 0 && e.row != m.capacity_row[i] && lp.row_lo[e.row] == 0 &&
                    lp.row_up[e.row] > 0 && std::isfinite(lp.row_up[e.row])) {
                    const signed char rst = s_.root_basis.state[n_cols + e.row];
                    if (rst == 2) dual_delta += root_row_dual_[e.row] * (e.value * delta);
                    else if (rst == 1) return std::nullopt;
                }
            }
        }
    }
    return s_.lp_bound + dollars(unit_standalone_[i]) * delta + dual_delta;
}

Book::OrderBounds Book::bounds(const OptionLeg& order) {
    OrderBounds b;
    b.upper = carry_upper(order);
    lp_only_ = true;
    try {
        b.lower = evaluate(order).lp_bound;
    } catch (...) {
        lp_only_ = false;
        throw;
    }
    lp_only_ = false;
    return b;
}

bool Book::fits(const OptionLeg& order, Money limit) {
    const Money up = carry_upper(order);
    if (up <= limit) return true;
    const double limit_usd = static_cast<double>(limit.micros()) / Money::per_dollar;
    if (const auto lo_fast = fast_lower_bound(order); lo_fast && *lo_fast > limit_usd * (1 + 1e-8) + 1e-6) return false;
    double lo = 0;
    lp_only_ = true;
    try {
        lo = evaluate(order).lp_bound;
    } catch (...) {
        lp_only_ = false;
        throw;
    }
    lp_only_ = false;
    if (lo > limit_usd * (1 + 1e-9)) return false;
    return what_if(order).total <= limit;
}

Solution Book::what_if(const OptionLeg& order) { return evaluate(order); }

Solution Book::evaluate(const OptionLeg& order) {
    // The book's pairing carried over the order is a valid answer from the start: the search
    // takes it as a cutoff and falls back on it past its pivot budget (bounds() needs only
    // the relaxation and skips it).
    std::optional<Solution> carried;
    if (!lp_only_) carried = carry(order, after(order), p_, s_);
    struct Clear {
        const Solution*& c;
        ~Clear() { c = nullptr; }
    } clear{carried_};
    carried_ = carried ? &*carried : nullptr;
    for (std::size_t i = 0; i < p_.options.size(); ++i) {
        const Option &a = p_.options[i].option, &b = order.option;
        if (a.underlying == b.underlying && a.type == b.type && a.strike == b.strike && a.expiry == b.expiry &&
            a.style == b.style && a.listing == b.listing && a.deliverable == b.deliverable && a.product == b.product &&
            p_.options.size() > 1) {
            const std::int64_t q = p_.options[i].quantity, after = q + order.quantity;
            if (after == 0) return price_close(static_cast<int>(i));
            if ((after > 0) == (q > 0) && order.value == p_.options[i].value)
                return price_resize(static_cast<int>(i), after);
        }
    }
    Trial t = price(after(order));
    if (t.shape_kept) restore_bounds();
    return std::move(t.solution);
}

Solution Book::what_if_stock(std::int64_t shares) {
    Trial t = price(after_stock(shares));
    if (t.shape_kept) restore_bounds();
    return std::move(t.solution);
}


// A fill re-solves the book cold, so the book's state (its pairing, basis and model) is
// what a new Book on the same positions would hold: what_if then depends on the positions
// and the order, never on the orders that came before. That costs a cold solve per fill
// (35 ms at 1,000 series) instead of a warm one (3 ms); fills are not on the pre-trade path.
void Book::fill(const OptionLeg& order) { reset(after(order)); }

void Book::fill_stock(std::int64_t shares) { reset(after_stock(shares)); }

Solution Book::canonical_what_if(const OptionLeg& order) const { return solve(after(order), r_, o_); }

namespace {

Order net(const Order& order) {
    Order n;
    n.stock_shares = order.stock_shares;
    for (const auto& l : order.options) {
        auto it = std::find_if(n.options.begin(), n.options.end(),
                               [&](const OptionLeg& m) { return same_series(m.option, l.option); });
        if (it == n.options.end()) {
            n.options.push_back(l);
        } else {
            it->quantity += l.quantity;
            it->value = l.value;
        }
    }
    std::erase_if(n.options, [](const OptionLeg& l) { return l.quantity == 0; });
    return n;
}

bool single(const Order& n) { return n.stock_shares == 0 && n.options.size() == 1; }

}  // namespace

Portfolio Book::after(const Order& order) const {
    Portfolio q = p_;
    for (const auto& l : order.options) q = apply_order(std::move(q), l);
    if (order.stock_shares != 0) q = apply_stock(std::move(q), order.stock_shares);
    return q;
}

// Carried leg by leg, each from the previous leg's portfolio and pairing, so positions
// line up with after(order). Stock is not carried.
std::optional<Solution> Book::carry(const Order& order) const {
    if (order.stock_shares != 0) return std::nullopt;
    Portfolio p = p_;
    Solution s = s_;
    for (const auto& l : order.options) {
        Portfolio q = apply_order(p, l);
        s = carry(l, q, p, s);
        p = std::move(q);
    }
    return s;
}

Solution Book::evaluate(const Order& order) {
    std::optional<Solution> carried;
    if (!lp_only_) carried = carry(order);
    struct Clear {
        const Solution*& c;
        ~Clear() { c = nullptr; }
    } clear{carried_};
    carried_ = carried ? &*carried : nullptr;
    Trial t = price(after(order));
    if (t.shape_kept) restore_bounds();
    return std::move(t.solution);
}

Solution Book::what_if(const Order& order) {
    const Order n = net(order);
    if (single(n)) return what_if(n.options.front());
    if (n.options.empty()) return n.stock_shares == 0 ? s_ : what_if_stock(n.stock_shares);
    return evaluate(n);
}

Book::OrderBounds Book::bounds(const Order& order) {
    const Order n = net(order);
    if (single(n)) return bounds(n.options.front());
    OrderBounds b;
    if (auto c = carry(n)) {
        b.upper = c->total;
    } else {
        const Portfolio q = after(n);
        for (const auto& l : q.options) b.upper += separate({l}, q.market, r_).total();
        if (q.stock.shares != 0) b.upper += stock(q.stock, r_).total();
    }
    lp_only_ = true;
    try {
        b.lower = evaluate(n).lp_bound;
    } catch (...) {
        lp_only_ = false;
        throw;
    }
    lp_only_ = false;
    return b;
}

bool Book::fits(const Order& order, Money limit) {
    const Order n = net(order);
    if (single(n)) return fits(n.options.front(), limit);
    const OrderBounds b = bounds(n);
    if (b.upper <= limit) return true;
    if (b.lower > static_cast<double>(limit.micros()) / Money::per_dollar * (1 + 1e-9)) return false;
    return what_if(n).total <= limit;
}

Solution Book::canonical_what_if(const Order& order) const { return solve(after(net(order)), r_, o_); }

void Book::fill(const Order& order) { reset(after(net(order))); }

void Book::update_marks(const Market& market, const std::vector<OptionLeg>& marks) {
    Portfolio q = p_;
    q.market = market;
    for (const auto& m : marks)
        for (auto& l : q.options)
            if (same_series(l.option, m.option)) l.value = m.value;
    if (q.stock.shares != 0) q.stock.price = market.underlying;
    reset(std::move(q));
}

}  // namespace pairing
