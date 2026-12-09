// Phase 3 benchmarks (docs/plan.md). Regenerates every table in docs/benchmarks.md from
// fixed seeds:
//
//   tools/run_guarded.sh -m 4096 -t 3000 -- build/pairing_bench > docs/benchmarks.md
//
// Times are wall-clock on whatever machine runs it; everything else is deterministic.

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

#include "books.hpp"
#include "pairing/solver.hpp"
#ifdef PAIRING_BENCH_HIGHS
#include "highs_oracle.hpp"
#endif

using namespace pairing;

namespace {

double dollars(Money m) { return static_cast<double>(m.micros()) / Money::per_dollar; }

double seconds_since(std::chrono::steady_clock::time_point t0) {
    return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
}

struct Stats {
    std::vector<double> v;
    void add(double x) { v.push_back(x); }
    double mean() const { return v.empty() ? 0 : std::accumulate(v.begin(), v.end(), 0.0) / v.size(); }
    double quantile(double q) const {
        if (v.empty()) return 0;
        std::vector<double> s = v;
        std::sort(s.begin(), s.end());
        return s[std::min(s.size() - 1, static_cast<std::size_t>(q * (s.size() - 1) + 0.5))];
    }
    double max() const { return v.empty() ? 0 : *std::max_element(v.begin(), v.end()); }
};

std::string pct(double x, int digits = 2) {
    char b[32];
    std::snprintf(b, sizeof b, "%.*f%%", digits, 100 * x);
    return b;
}
std::string num(double x, int digits = 3) {
    char b[32];
    if (std::fabs(x) >= 1000) std::snprintf(b, sizeof b, "%.0f", x);
    else std::snprintf(b, sizeof b, "%.*g", digits, x);
    return b;
}
std::string ms(double s) {
    char b[32];
    if (s < 1) std::snprintf(b, sizeof b, "%.2f ms", 1000 * s);
    else std::snprintf(b, sizeof b, "%.2f s", s);
    return b;
}

struct Case {
    std::string family;
    Portfolio p;
};

std::vector<Case> family(const std::string& name, int count, std::uint64_t seed) {
    std::mt19937_64 rng(seed);
    std::vector<Case> out;
    for (int k = 0; k < count; ++k) {
        Portfolio p = name == "retail"     ? books::retail(rng)
                      : name == "adjusted" ? books::adjusted(rng)
                                           : books::market_maker(rng, books::pick(rng, 10, 40));
        if (!p.options.empty()) out.push_back({name, std::move(p)});
    }
    return out;
}

// Adversarial books: retail books chosen for how badly greedy pairs them. Of 4,000 seeded
// books, the 100 with the largest greedy excess over the optimum are kept.
std::vector<Case> adversarial(const RuleSet& r) {
    std::vector<Case> pool = family("retail", 4000, 3'003);
    std::vector<std::pair<double, int>> score;
    const SolveOptions exact{1, 0};
    for (int i = 0; i < static_cast<int>(pool.size()); ++i) {
        double g = dollars(greedy(pool[i].p, r).total), o = dollars(solve(pool[i].p, r, exact).total);
        score.push_back({g > 0 ? (g - o) / g : 0, i});
    }
    std::sort(score.rbegin(), score.rend());
    std::vector<Case> out;
    for (int k = 0; k < 100 && k < static_cast<int>(score.size()); ++k) out.push_back({"adversarial", pool[score[k].second].p});
    return out;
}

void savings_table(const RuleSet& r) {
    std::cout << "## Savings against greedy\n\n"
              << "Each family's books are solved three ways under the default rule set: every position margined on its "
                 "own, the greedy baseline (`greedy` in `src/greedy.cpp`), and the solver. Books in these families have up "
                 "to about 40 series, so the solver runs exact (`rel_gap = 0`). Savings are relative to the all-standalone "
                 "requirement; the excess is greedy's requirement above the solver's, relative to greedy's.\n\n"
              << "| Family | Books | Series (mean) | Greedy saves | Solver saves | Greedy excess: mean | median | max | Solver "
                 "strictly better |\n|---|---|---|---|---|---|---|---|---|\n";
    std::vector<std::vector<Case>> fams = {family("retail", 500, 1'001), family("adjusted", 500, 2'002), adversarial(r),
                                           family("market_maker", 200, 4'004)};
    const SolveOptions exact{1, 0};
    for (const auto& cases : fams) {
        Stats series, gsave, osave, excess;
        int better = 0;
        for (const auto& c : cases) {
            Solution g = greedy(c.p, r), o = solve(c.p, r, exact);
            double sa = dollars(o.all_standalone), gt = dollars(g.total), ot = dollars(o.total);
            series.add(static_cast<double>(c.p.options.size()));
            gsave.add(sa > 0 ? (sa - gt) / sa : 0);
            osave.add(sa > 0 ? (sa - ot) / sa : 0);
            excess.add(gt > 0 ? (gt - ot) / gt : 0);
            better += o.total < g.total;
        }
        std::cout << "| " << cases.front().family << " | " << cases.size() << " | " << num(series.mean()) << " | "
                  << pct(gsave.mean()) << " | " << pct(osave.mean()) << " | " << pct(excess.mean()) << " | "
                  << pct(excess.quantile(0.5)) << " | " << pct(excess.max()) << " | " << better << " |\n";
    }
    std::cout << "\nThe adversarial family is selected, not constructed: the 100 of 4,000 seeded retail books on which "
                 "greedy does worst.\n\n";
}

void integrality_table(const RuleSet& r) {
    std::cout << "## Continuous against whole-contract\n\n"
              << "The gap is the whole-contract requirement above the continuous (LP) bound, relative to the whole-contract "
                 "requirement, from the exact solve.\n\n"
              << "| Family | Books | LP already whole | Gap: mean | p90 | max |\n|---|---|---|---|---|---|\n";
    std::vector<std::vector<Case>> fams = {family("retail", 500, 1'001), family("adjusted", 500, 2'002),
                                           family("market_maker", 200, 4'004)};
    const SolveOptions exact{1, 0};
    for (const auto& cases : fams) {
        Stats gap;
        int whole = 0;
        for (const auto& c : cases) {
            Solution o = solve(c.p, r, exact);
            gap.add(o.gap);
            whole += o.lp_integral;
        }
        std::cout << "| " << cases.front().family << " | " << cases.size() << " | " << whole << " | " << pct(gap.mean(), 3)
                  << " | " << pct(gap.quantile(0.9), 3) << " | " << pct(gap.max(), 3) << " |\n";
    }
    std::cout << "\n";
}

void timing_table(const RuleSet& r) {
    std::cout << "## Solve time by size\n\n"
              << "Market-maker books of exactly n series (both sides, 1 to 50 contracts, eight expirations, stock half the "
                 "time), solved with the defaults (`rel_gap` 1%) and a budget of 3,000 nodes. The proven gap is against "
                 "the solver's own bound.\n\n"
              << "| Series | Books | Model rows x cols (median) | Time: median | p90 | max | Nodes (median) | Stopped at budget | "
                 "Proven gap (max) |\n|---|---|---|---|---|---|---|---|---|\n";
    const int sizes[] = {10, 30, 100, 300, 1000, 5000};
    const int counts[] = {50, 50, 20, 10, 1, 1};
    for (int z = 0; z < 6; ++z) {
        std::mt19937_64 rng(5'000 + sizes[z]);
        Stats t, nodes, rows, cols, gap;
        int stopped = 0;
        for (int k = 0; k < counts[z]; ++k) {
            Portfolio p = books::market_maker(rng, sizes[z]);
            SolveOptions o;
            o.node_limit = 3000;
            auto t0 = std::chrono::steady_clock::now();
            Solution s = solve(p, r, o);
            t.add(seconds_since(t0));
            nodes.add(s.nodes);
            rows.add(s.rows);
            cols.add(s.columns);
            gap.add(s.proven_gap);
            stopped += s.status == MipStatus::node_limit;
        }
        std::cout << "| " << sizes[z] << " | " << counts[z] << " | " << num(rows.quantile(0.5), 4) << " x "
                  << num(cols.quantile(0.5), 5) << " | " << ms(t.quantile(0.5)) << " | " << ms(t.quantile(0.9)) << " | "
                  << ms(t.max()) << " | " << num(nodes.quantile(0.5), 5) << " | " << stopped << " | " << pct(gap.max())
                  << " |\n";
    }
    std::cout << "\n";
}

// Pre-trade check (plan, "Pre-trade check"): a Book holds one market-maker book solved,
// and each order is priced from its optimum. Resizes keep the model's shape; new series and
// closes rebuild it. Each order is priced against the same book (what_if, not fill), and
// the first 20 of each kind are also solved cold, to compare totals.
void orders_table(const RuleSet& r) {
    std::cout << "## Pre-trade check\n\n"
              << "One market-maker book per size (and two 1,000-series books on a skewed chain: strikes $1 to $25 apart, 14 "
                 "expirations out to two years, marks from a skewed volatility surface; one of American equity options with "
                 "stock, one of European index options), held in a `Book` and solved once with the defaults (`rel_gap` 1%, 3,000 "
                 "nodes). Each order is priced from the book's optimum with `Book::what_if`. A resize adds or removes 1 to 10 "
                 "contracts of a held series without closing it; a new series is a series the book does not hold; a close "
                 "sells or buys back a whole position. The last three are orders of several legs (`Book::what_if(Order)`): four held "
                 "series resized together; a roll, closing a series and opening the same size half a strike step up; and "
                 "an iron condor of four series the book does not hold. Against cold is the order's total less a cold `solve()` of the book "
                 "after the order, relative to it, over the first 20 orders of each kind (10 at 5,000 series). Bounds is `Book::bounds`, "
                 "a lower bound from the warm continuous relaxation and an upper bound from the book's pairing carried "
                 "over; its band is (upper - lower) / upper.\n\n"
              << "| Book | Book solve | Order | Orders | Median | p90 | p99 | Max | Against cold: mean | min | max | "
                 "Bounds: median | max | band median | band p90 |\n"
                 "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|\n";
    // The last two rows are 1,000-series books on the skewed chain (books::skewed).
    const int rows[] = {100, 300, 1000, 5000, -1000, -1001};
    for (int row : rows) {
        const int n = row < 0 ? 1000 : row;
        std::mt19937_64 rng(row < 0 ? 8'000 - row : 5'000 + n);  // market maker: the timing table's first book
        Portfolio p = row < 0 ? books::skewed(rng, n, row == -1001) : books::market_maker(rng, n);
        const std::string label = row == -1000 ? "1000 skewed" : row == -1001 ? "1000 skewed index" : std::to_string(n);
        SolveOptions o;
        o.node_limit = 3000;
        auto t0 = std::chrono::steady_clock::now();
        Book book(p, r, o);
        const double book_s = seconds_since(t0);
        std::mt19937_64 orders(9'000 + n);
        const int few = n == 5000 ? 30 : n == 1000 ? 20 : 50;
        const int count[] = {n == 5000 ? 30 : 200, few, few, few, few, few};
        const int cold_count = n == 5000 ? 10 : 20;  // a cold 5,000-series solve takes about 2 s
        const char* names[] = {"resize", "new series", "close", "4 resizes", "roll", "new condor"};
        for (int kind = 0; kind < 6; ++kind) {
            Stats t, diff, bt, band;
            for (int k = 0; k < count[kind]; ++k) {
                const int i = gen::uniform_int(orders, 0, static_cast<int>(p.options.size()) - 1);
                OptionLeg order = p.options[i];
                Portfolio after = p;
                Order package;
                if (kind == 3) {
                    // Four held series resized together, without closing or flipping any.
                    for (int l = 0; l < 4; ++l) {
                        const int j = l == 0 ? i : gen::uniform_int(orders, 0, static_cast<int>(p.options.size()) - 1);
                        OptionLeg leg = p.options[j];
                        const std::int64_t q = after.options[j].quantity;
                        std::int64_t d = gen::uniform_int(orders, 1, 10) * (gen::uniform_01(orders) < 0.5 ? 1 : -1);
                        if ((q > 0) != (q + d > 0) || q + d == 0) d = -d;
                        leg.quantity = d;
                        after.options[j].quantity += d;
                        package.options.push_back(leg);
                    }
                } else if (kind == 4) {
                    // Close a series and reopen the same size half a strike step up.
                    OptionLeg close = order, open = order;
                    close.quantity = -order.quantity;
                    open.option.strike = open.option.strike + Money::from_micros(5'000);
                    package.options = {close, open};
                    after.options[i] = open;
                } else if (kind == 5) {
                    // An iron condor in four series the book does not hold, around a held strike.
                    const std::int64_t q = gen::uniform_int(orders, 1, 10) * (gen::uniform_01(orders) < 0.5 ? 1 : -1);
                    const Money k0 = order.option.strike + Money::from_micros(5'000);
                    const double offsets[] = {-4, -2, 2, 4};
                    const std::int64_t signs[] = {1, -1, -1, 1};
                    for (int l = 0; l < 4; ++l) {
                        OptionLeg leg = order;
                        leg.option.type = l < 2 ? OptionType::put : OptionType::call;
                        leg.option.strike = k0 + Money::dollars(offsets[l]);
                        leg.quantity = signs[l] * q;
                        package.options.push_back(leg);
                        after.options.push_back(leg);
                    }
                } else if (kind == 0) {
                    const std::int64_t q = order.quantity;
                    std::int64_t d = gen::uniform_int(orders, 1, 10) * (gen::uniform_01(orders) < 0.5 ? 1 : -1);
                    if ((q > 0) != (q + d > 0) || q + d == 0) d = -d;
                    order.quantity = d;
                    after.options[i].quantity += d;
                } else if (kind == 1) {
                    // Half a strike step off the book's grid, so the series is new.
                    order.option.strike = order.option.strike + Money::from_micros(5'000);
                    order.quantity = gen::uniform_int(orders, 1, 10) * (gen::uniform_01(orders) < 0.5 ? 1 : -1);
                    after.options.push_back(order);
                } else {
                    order.quantity = -order.quantity;
                    after.options.erase(after.options.begin() + i);
                }
                t0 = std::chrono::steady_clock::now();
                Solution w = kind >= 3 ? book.what_if(package) : book.what_if(order);
                t.add(seconds_since(t0));
                t0 = std::chrono::steady_clock::now();
                const Book::OrderBounds b = kind >= 3 ? book.bounds(package) : book.bounds(order);
                bt.add(seconds_since(t0));
                band.add((dollars(b.upper) - b.lower) / dollars(b.upper));
                if (k < cold_count) {
                    const double cold = dollars(solve(after, r, o).total);
                    diff.add((dollars(w.total) - cold) / cold);
                }
            }
            std::cout << "| " << label << " | " << ms(book_s) << " | " << names[kind] << " | " << count[kind] << " | "
                      << ms(t.quantile(0.5)) << " | " << ms(t.quantile(0.9)) << " | " << ms(t.quantile(0.99)) << " | "
                      << ms(t.max()) << " | " << pct(diff.mean(), 4) << " | " << pct(*std::min_element(diff.v.begin(), diff.v.end()), 4)
                      << " | " << pct(diff.max(), 4) << " | " << ms(bt.quantile(0.5)) << " | " << ms(bt.max()) << " | "
                      << pct(band.quantile(0.5), 4) << " | " << pct(band.quantile(0.9), 4) << " |\n";
        }
    }
    std::cout << "\n";
}

// Plan Phase 4: the strike dynamic program against branch-and-bound on the books it
// covers. Straddles are off in both, since the DP does not model them.
void dp_table(const RuleSet& r) {
    std::cout << "## Strike dynamic program\n\n"
              << "One-expiration books of n 100-share series, both sides, no stock, straddles off. The DP is exact; "
                 "branch-and-bound runs exact (`rel_gap` 0) and with the default 1%. The DP stops after generating 5,000,000 states, B&B at 20,000 nodes. "
                 "Excess is over the exact optimum.\n\n"
              << "| Series | Contracts per series | Books | DP: median | max | States generated (median) | DP stopped | B&B exact: "
                 "median | max | B&B 1%: median | max | B&B 1% excess (max) |\n|---|---|---|---|---|---|---|---|---|---|---|---|\n";
    const int sizes[] = {10, 10, 30, 100, 100};
    const int quantity[] = {5, 50, 5, 1, 5};
    const int counts[] = {50, 20, 20, 10, 10};
    for (int z = 0; z < 5; ++z) {
        std::mt19937_64 rng(7'000 + 10 * sizes[z] + quantity[z]);
        Stats dt, states, et, gt, excess;
        int stopped = 0;
        for (int k = 0; k < counts[z]; ++k) {
            Portfolio p = books::one_expiry(rng, sizes[z], quantity[z]);
            SolveOptions exact{1, 0}, fast;
            exact.straddles = fast.straddles = false;
            auto t0 = std::chrono::steady_clock::now();
            Solution d = solve_strike_dp(p, r);
            dt.add(seconds_since(t0));
            states.add(d.nodes);
            stopped += d.status != MipStatus::optimal;
            t0 = std::chrono::steady_clock::now();
            Solution e = solve(p, r, exact);
            et.add(seconds_since(t0));
            t0 = std::chrono::steady_clock::now();
            Solution g = solve(p, r, fast);
            gt.add(seconds_since(t0));
            if (d.status == MipStatus::optimal && e.status == MipStatus::optimal && d.total != e.total) std::cerr << "dp and b&b disagree\n";
            double opt = dollars(e.total);
            excess.add(opt > 0 ? (dollars(g.total) - opt) / opt : 0);
        }
        std::cout << "| " << sizes[z] << " | 1-" << quantity[z] << " | " << counts[z] << " | " << ms(dt.quantile(0.5))
                  << " | " << ms(dt.max()) << " | " << num(states.quantile(0.5), 6) << " | " << stopped << " | "
                  << ms(et.quantile(0.5)) << " | " << ms(et.max()) << " | " << ms(gt.quantile(0.5)) << " | "
                  << ms(gt.max()) << " | " << pct(excess.max()) << " |\n";
    }
    std::cout << "\n";
}

void batch_table(const RuleSet& r) {
    std::cout << "## Batch throughput\n\n"
              << "Accounts that hold the same series in different sizes share the model's matrix and costs; only bounds "
                 "differ (spec §3.2), so one account's root basis can start the next. Each batch is 200 accounts on one "
                 "chain: the same series and signs, sizes redrawn per account.\n\n"
              << "| Series | Accounts | Cold: accounts/s | Warm: accounts/s | Root iterations: cold | warm |\n"
                 "|---|---|---|---|---|---|\n";
    for (int n : {10, 30, 100}) {
        std::mt19937_64 rng(6'000 + n);
        Portfolio base = books::market_maker(rng, n);
        std::vector<Portfolio> accounts;
        for (int a = 0; a < 200; ++a) {
            Portfolio p = base;
            for (auto& l : p.options) l.quantity = (l.quantity > 0 ? 1 : -1) * books::pick(rng, 1, 50);
            if (p.stock.shares != 0) p.stock.shares = (p.stock.shares > 0 ? 100 : -100) * books::pick(rng, 1, 100);
            accounts.push_back(std::move(p));
        }
        double cold_s = 0, warm_s = 0, cold_it = 0, warm_it = 0;
        for (int pass = 0; pass < 2; ++pass) {
            LpBasis basis;
            auto t0 = std::chrono::steady_clock::now();
            for (const auto& p : accounts) {
                SolveOptions o;
                if (pass == 1) o.warm_start = basis;
                Solution s = solve(p, r, o);
                basis = s.root_basis;
                (pass ? warm_it : cold_it) += static_cast<double>(s.root_iterations);
            }
            (pass ? warm_s : cold_s) = seconds_since(t0);
        }
        std::cout << "| " << n << " | " << accounts.size() << " | " << num(accounts.size() / cold_s, 4) << " | "
                  << num(accounts.size() / warm_s, 4) << " | " << num(cold_it / accounts.size(), 4) << " | "
                  << num(warm_it / accounts.size(), 4) << " |\n";
    }
    std::cout << "\nBatches use the defaults (`rel_gap` 1%, 20,000 nodes). Warm starts change only the root LP; "
                 "branch-and-bound nodes start from their own bases either way.\n\n";
}

#ifdef PAIRING_BENCH_HIGHS
void highs_table(const RuleSet& r) {
    struct Set {
        std::string name;
        std::vector<Portfolio> books;
        int series = 0;
    };
    std::vector<Set> sets;
    {
        Set s{"retail", {}, 0};
        for (auto& c : family("retail", 200, 1'001)) s.books.push_back(c.p);
        sets.push_back(std::move(s));
    }
    for (int n : {10, 30, 100, 300, 1000, 5000}) {
        Set s{"market maker, " + std::to_string(n) + " series", {}, n};
        std::mt19937_64 rng(5'000 + n);
        const int count = n <= 30 ? 30 : n == 100 ? 10 : n == 300 ? 5 : 1;
        for (int k = 0; k < count; ++k) s.books.push_back(books::market_maker(rng, n));
        sets.push_back(std::move(s));
    }

    std::cout << "## Against HiGHS\n\n"
              << "The same models handed to HiGHS 1.16 (one thread, a 120 s limit per model). Solver times include "
                 "building the model; HiGHS times are its `run()` alone, presolve included. The solver runs with its "
                 "defaults and a budget of 3,000 nodes.\n\n"
              << "### Both stopping at 1%\n\n"
              << "HiGHS with `mip_rel_gap = 0.01`, the solver with its default `rel_gap` of 1%: each may stop once its "
                 "answer is proven within 1% of optimal. Speedup is the median over books of HiGHS's time over the "
                 "solver's, among books whose model has columns. Against HiGHS is the solver's requirement relative to HiGHS's (negative: lower).\n\n"
              << "| Books | Count | Solver: median | max | HiGHS: median | max | HiGHS hit its limit | Speedup: median | "
                 "min | Against HiGHS: mean | max |\n|---|---|---|---|---|---|---|---|---|---|---|\n";
    for (const auto& set : sets) {
        Stats ours, theirs, speedup, diff;
        int limited = 0;
        for (const auto& p : set.books) {
            SolveOptions o;
            o.node_limit = 3000;
            auto t0 = std::chrono::steady_clock::now();
            Solution s = solve(p, r, o);
            const double t = seconds_since(t0);
            ours.add(t);
            Model m = build_model(p, r, o);
            oracle::Oracle h = oracle::highs(m, true, 120, 0.01);
            theirs.add(h.seconds);
            if (h.status != HighsModelStatus::kOptimal) {
                ++limited;
                continue;
            }
            if (m.lp.cols() > 0) speedup.add(h.seconds / std::max(t, 1e-9));  // no model: HiGHS does not run
            diff.add((dollars(s.total) - h.objective) / std::max(1.0, h.objective));
        }
        std::cout << "| " << set.name << " | " << set.books.size() << " | " << ms(ours.quantile(0.5)) << " | "
                  << ms(ours.max()) << " | " << ms(theirs.quantile(0.5)) << " | " << ms(theirs.max()) << " | " << limited
                  << " | " << num(speedup.quantile(0.5)) << "x | " << num(speedup.v.empty() ? 0 : *std::min_element(speedup.v.begin(), speedup.v.end()))
                  << "x | " << pct(diff.mean(), 3) << " | " << pct(diff.max(), 3) << " |\n";
    }

    std::cout << "\n### Against HiGHS's proven optimum\n\n"
              << "HiGHS with `mip_rel_gap = 0`, so its value is optimal; the solver at its default 1% and at 0.1%. "
                 "Above optimum is the solver's requirement over HiGHS's.\n\n"
              << "| Books | Count | HiGHS exact: median | max | HiGHS hit its limit | Solver 1%: median | Above optimum: "
                 "mean | max | Solver 0.1%: median | Above optimum: mean | max |\n|---|---|---|---|---|---|---|---|---|---|---|\n";
    for (const auto& set : sets) {
        if (set.series > 100) continue;
        Stats theirs, t1, t01, a1, a01;
        int limited = 0;
        for (const auto& p : set.books) {
            SolveOptions o;
            o.node_limit = 3000;
            auto t0 = std::chrono::steady_clock::now();
            Solution s1 = solve(p, r, o);
            t1.add(seconds_since(t0));
            SolveOptions o01 = o;
            o01.rel_gap = 0.001;
            t0 = std::chrono::steady_clock::now();
            Solution s01 = solve(p, r, o01);
            t01.add(seconds_since(t0));
            Model m = build_model(p, r, o);
            oracle::Oracle h = oracle::highs(m, true, 120);
            theirs.add(h.seconds);
            if (h.status != HighsModelStatus::kOptimal) {
                ++limited;
                continue;
            }
            a1.add((dollars(s1.total) - h.objective) / std::max(1.0, h.objective));
            a01.add((dollars(s01.total) - h.objective) / std::max(1.0, h.objective));
        }
        std::cout << "| " << set.name << " | " << set.books.size() << " | " << ms(theirs.quantile(0.5)) << " | "
                  << ms(theirs.max()) << " | " << limited << " | " << ms(t1.quantile(0.5)) << " | " << pct(a1.mean(), 3)
                  << " | " << pct(a1.max(), 3) << " | " << ms(t01.quantile(0.5)) << " | " << pct(a01.mean(), 3) << " | "
                  << pct(a01.max(), 3) << " |\n";
    }
    std::cout << "\nCases where HiGHS hit its limit are left out of the comparison columns.\n\n";
}
#endif

}  // namespace

int main(int argc, char** argv) {
    RuleSet r;  // the defaults: maintenance basis, pairwise expirations
    const std::string only = argc > 1 ? argv[1] : "";
    std::cout << "# Benchmarks\n\nGenerated by `build/pairing_bench` (`bench/bench.cpp`) from fixed seeds; see "
                 "`bench/books.hpp` for the generators. Requirements and counts are deterministic; times depend on the "
                 "machine.\n\n";
    if (only.empty() || only == "savings") savings_table(r);
    if (only.empty() || only == "integrality") integrality_table(r);
    if (only.empty() || only == "timing") timing_table(r);
    if (only.empty() || only == "batch") batch_table(r);
    if (only.empty() || only == "orders") orders_table(r);
    if (only.empty() || only == "dp") dp_table(r);
#ifdef PAIRING_BENCH_HIGHS
    if (only.empty() || only == "highs") highs_table(r);
#else
    std::cout << "## Against HiGHS\n\nNot run: this build has no HiGHS.\n";
#endif
    return 0;
}
