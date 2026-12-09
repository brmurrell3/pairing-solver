#pragma once

#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <vector>

#include "pairing/margin.hpp"
#include "pairing/simplex.hpp"

namespace pairing {

// One (account, underlying) subproblem (spec §3.2).
struct Portfolio {
    std::vector<OptionLeg> options;  // one per series; quantity in whole contracts, signed
    StockLeg stock;                  // shares == 0: no stock line
    Market market;
};

// Quantity grid: structures use options in lots of 1/lots_per_contract of a contract
// (1: whole contracts; 100: hundredths). Shares stay whole, so every option's deliverable
// must be a multiple of lots_per_contract. The fully continuous grid is reported only as
// the LP lower bound (spec §3.4), never as an assignment.
struct SolveOptions {
    std::int64_t lots_per_contract = 1;
    // Branch-and-bound stops proving optimality once the total is within this fraction of
    // the best possible (owner, 2026-11-25: speed over the last 1%; docs/plan.md). 0 is exact.
    double rel_gap = 0.01;
    // A hit returns the best assignment found, with its status. 200,000 until 2026-11-26:
    // the cases that reach it have weak bounds (nearest_long, overlapping groups), not bad
    // answers. On the 1,000-case HiGHS test, 20,000 keeps every answer within 1% of HiGHS
    // and cuts our time from 28 to 4.9 s; the slowest case from 15 to 1.5 s.
    long node_limit = 20'000;
    // Warm start for a batch (spec §3.2): the root basis of a previous solve whose model
    // had the same shape, as Solution::root_basis returns it. Empty: a cold start.
    LpBasis warm_start{};
    // Short straddles (R6) of one lot size use a compact form, two columns per short, when a
    // class has more put-call pairs than this; otherwise one template per pair, which
    // branches faster on small books. Both give the same optimum.
    std::int64_t compact_straddle_pairs = 256;
    // The compact form's matching rows: written directly, a class of k shorts adds O(k²)
    // nonzeros; above this many shorts, a running balance with O(k) instead. Both give the
    // same optimum. 2,000 (agent's choice, docs/plan.md Phase 8): a 5,000-series book's class
    // of 2,531 shorts takes the balance, a 1,000-series book's of 487 does not.
    int straddle_chain_shorts = 2000;
    // A max-loss group's loss rows: written directly, a nonzero per member and strike where
    // it pays; above this many member-strike pairs, the strike walk's recursion with O(1)
    // nonzeros per member instead (Builder::group). Same optimum. 2,000,000 (agent's choice,
    // docs/plan.md Phase 8): a 5,000-series book's group (5,000 x about 1,250) takes the walk,
    // a 1,000-series book's (1,000 x about 250) does not.
    std::int64_t strike_walk_entries = 2'000'000;
    // A Book's order search: each rounding dive's pivot budget, after which the order's
    // answer is the better of what the search found and the book's pairing carried over the
    // order (Book::bounds's upper bound), which the search starts from as a cutoff. 150
    // (agent's choice, docs/plan.md Phase 8): on a 5,000-series book it took the per-order
    // p99 from 108 to 99 ms or less at answers within 0.05% of a cold solve; a 1,000-series
    // book's dives rarely reach it. solve() has no carried pairing and ignores it.
    long dive_pivot_limit = 150;
    // false: no short straddles (R6), a template policy (spec §3.3). The strike dynamic
    // program does not model them, so its tests compare against the solver with them off.
    bool straddles = true;
};

// A lot of a position as a Phase 1 leg: one lot of a contract delivering w units is an
// option delivering w / lots_per_contract units, so every Phase 1 formula applies unchanged.
OptionLeg lot_leg(const OptionLeg& position, std::int64_t lots, std::int64_t lots_per_contract);

enum class StructureKind {
    spread,
    straddle,
    covered_call,
    covered_put,
    protective_put,
    protective_call,
    conversion,
    reverse_conversion,
    collar,
    long_box,
};
const char* kind_name(StructureKind k);

// position: index into Portfolio::options, or stock_position for the stock line.
// quantity: lots of the option, or shares; positive, on the position's own side.
constexpr int stock_position = -1;
struct StructureLeg {
    int position = 0;
    std::int64_t quantity = 0;
};

// Legs are in the order the Phase 1 function for the kind takes them: the stock line first,
// then, for straddle: put, call; conversion: call, put; reverse conversion: call, put;
// collar: put, call; long box and spread: any order.
struct Structure {
    StructureKind kind = StructureKind::spread;
    std::vector<StructureLeg> legs;
    Requirement requirement;
};

struct Residual {
    StructureLeg leg;
    Requirement requirement;
};

struct Solution {
    MipStatus status = MipStatus::optimal;  // node_limit: valid but not within rel_gap
    std::int64_t lots_per_contract = 1;
    std::vector<Structure> structures;
    std::vector<Residual> residuals;
    Money total;           // from the checker
    Money all_standalone;  // every position margined on its own
    double lp_bound = 0;   // continuous relaxation, dollars
    double gap = 0;        // (total - lp_bound) / total
    double bound = 0;      // proven lower bound on the optimal total, dollars
    double proven_gap = 0; // (total - bound) / total; at most rel_gap unless status is node_limit
    // ∂total/∂(position size) from the continuous solve, per contract (options) or per share
    // (stock): what one more unit of the position adds, or closing one frees. One-sided
    // when the LP is degenerate.
    std::vector<double> shadow_options;
    double shadow_stock = 0;

    // Diagnostics.
    double lp_objective = 0;  // the model's value for the reported assignment, dollars
    bool lp_integral = false; // the continuous optimum was already on the grid
    int rows = 0, columns = 0, nodes = 0;
    long iterations = 0;
    long root_iterations = 0;
    LpBasis root_basis;  // for SolveOptions::warm_start on the next account
};

// The positions sorted by series (underlying, product, type, expiration, strike,
// deliverable, style, listing), then quantity and value. original, if given, receives each
// sorted position's index in p. solve() and Book work in this order, so their answers do
// not depend on the order positions are listed in.
Portfolio canonical(const Portfolio& p, std::vector<int>* original = nullptr);

Solution solve(const Portfolio& p, const RuleSet& r, const SolveOptions& o = {});

// The Phase 3 baseline: fixed template priority (verticals and calendars, merged into iron
// condors where cheaper, then straddles, then stock against single options), nearest
// strikes first, two legs at a time, no revisiting. Only
// lots_per_contract is read from o. Fills structures, residuals, total and all_standalone.
Solution greedy(const Portfolio& p, const RuleSet& r, const SolveOptions& o = {});

// Spec §3.4 item 2: dynamic program over the strikes, exact for whole contracts. Scope:
// options only, of one style, listing, expiration and deliverable, without straddles (R6),
// so the answer is one max-loss group plus standalone residuals; it matches solve() with
// SolveOptions::straddles off. Throws std::invalid_argument outside that scope. A hit of
// state_limit returns status node_limit with every position standalone. Solution::nodes
// counts the states generated. Complexity: docs/proofs.md, "Strike dynamic program".
struct DpOptions {
    long state_limit = 5'000'000;
};
Solution solve_strike_dp(const Portfolio& p, const RuleSet& r, const DpOptions& o = {});

// The independent checker. Re-derives every structure's validity and requirement and
// every residual's requirement with the Phase 1 engine, checks that structures and
// residuals use each position exactly, writes the requirements into s, and returns the
// exact total. Throws std::invalid_argument naming the first violation.
Money check_solution(const Portfolio& p, const RuleSet& r, Solution& s);

// The model of spec §2 for one subproblem, specialized as spec §3.1 describes. Exposed
// for the differential tests, which hand the same LP to HiGHS.
struct Model {
    Lp lp;
    std::vector<bool> integer;
    std::vector<int> priority;  // branching priority per column; higher branches first
    Money constant;  // all-standalone total in the LP's per-unit costs; objective = constant + lp
    std::int64_t lots_per_contract = 1;

    // What each column means, for reading a solution back.
    struct Column {
        // straddle_cheap and straddle_expensive: lots of a short option that join short
        // straddles (R6) on the cheaper or the dearer side; see Builder::straddles.
        // straddle_balance: a running balance of one class's cheap and dear lots by rank.
        // payoff, slope: a group's payoff P_k at a strike and running units D_k (Builder::group).
        enum Kind { template_unit, member, loss, aggregate, straddle_cheap, straddle_expensive, straddle_balance, payoff, slope } kind;
        int index;  // template, group, or straddle class
        int position = 0;
        int rank = 0;  // straddle columns: the option's place in its class's order
    };
    std::vector<Column> column;
    struct Template {
        StructureKind kind;
        std::vector<StructureLeg> legs;  // per unit of the template
    };
    std::vector<Template> templates;
    int groups = 0;
    int straddle_classes = 0;
    // Per option position, then the stock line: the capacity row, or -1 when the row was
    // dropped because one column alone uses it; capacity_column is then that column.
    std::vector<int> capacity_row;
    std::vector<int> capacity_column;
    // Per row and per column: a hash of what it stands for (its kind and the series it
    // involves, not their indices), equal across two books for the same row or column. A
    // Book uses them to start an order whose model differs from the book's at the book's
    // basis (map_basis in src/solver.cpp).
    std::vector<std::uint64_t> row_key, col_key;
    // Per group: its loss column and its payoff and running-unit columns, by strike. Per
    // member column: one lot's least and greatest value over the group's strikes, which
    // bound the group's loss and payoff (a Book updates those bounds on a resize).
    struct Group {
        int loss = -1;
        std::vector<int> payoff, slope;
        double t_up = 0, best_sum = 0, short_units = 0, long_units = 0;
    };
    std::vector<Group> group;
    std::vector<double> member_worst, member_best;
};

Model build_model(const Portfolio& p, const RuleSet& r, const SolveOptions& o = {});

// An order of several legs that fill together, such as a spread, a roll or an option with
// its stock hedge. Each option leg is as in Book::what_if(OptionLeg); legs on the same series
// are netted, the last one's mark kept.
struct Order {
    std::vector<OptionLeg> options;
    std::int64_t stock_shares = 0;  // bought, negative sold
};

// A pre-trade check: one subproblem kept solved between orders, so pricing an order starts
// from the book's optimum instead of from scratch (docs/plan.md, "Pre-trade check"). An
// order that changes the size of a series the book holds, without closing it or turning it
// from long to short, moves only bounds: the re-solve keeps the book's basis and inverse and
// starts from its pairing where that still fits. Any other order (a new series, a close, a
// sign flip, the first stock) builds a new model, started from the book's root basis and
// pairing matched row by row and column by column (Model::row_key). Either way the result
// is solve()'s, within SolveOptions::rel_gap; SolveOptions::warm_start is ignored.
class Book {
public:
    Book(Portfolio p, RuleSet r, SolveOptions o = {});
    ~Book();
    Book(const Book&) = delete;
    Book& operator=(const Book&) = delete;

    // In canonical order (see canonical()); solution positions index into it.
    const Portfolio& portfolio() const { return p_; }
    const Solution& solution() const { return s_; }

    // The book's solution if the order filled. order.quantity is the contracts bought
    // (negative: sold) of order.option's series; order.value is the series' new mark. The
    // book is unchanged.
    Solution what_if(const OptionLeg& order);
    Solution what_if_stock(std::int64_t shares);  // shares bought, negative sold
    // Bounds on the book's requirement if the order filled, far cheaper than what_if.
    // lower (dollars) is the continuous relaxation re-solved from the book's basis, a few
    // pivots; no pairing can do better. upper is a pairing that is valid after the order,
    // priced by the checker: the book's, with added lots standalone and any structure that
    // used removed lots broken up. A pre-trade check can accept when upper is within the
    // limit and reject when lower exceeds it, and needs what_if only in between.
    struct OrderBounds {
        double lower = 0;
        Money upper;
    };
    OrderBounds bounds(const OptionLeg& order);
    // Whether the book's requirement after the order is within limit: from bounds() when
    // the limit is outside them, otherwise from what_if's pairing (false when that pairing
    // exceeds the limit, even if a better one, within rel_gap of it, might not).
    bool fits(const OptionLeg& order, Money limit);

    // The answer solve() gives for the book after the order: a cold solve, so a function of
    // the resulting positions alone, bit for bit, whatever the book's history. what_if is
    // warm-started and can return a different pairing within rel_gap (on a 1,000-series
    // book, totals up to 0.007% apart); this costs a cold solve instead (about 35 ms there).
    Solution canonical_what_if(const OptionLeg& order) const;

    // Fills the order. The book is then re-solved cold, so its state, and every later
    // what_if, is the same as for a new Book on the same positions.
    void fill(const OptionLeg& order);
    void fill_stock(std::int64_t shares);

    // The same for an order of several legs, priced as one change. A one-leg order takes the
    // one-leg paths. Otherwise the legs are applied together: if only sizes change, the book's
    // own simplex re-solves with new bounds; else a new model starts from the book's basis.
    // Without stock, the book's pairing carried over each leg in turn is the search's cutoff
    // and the upper bound; with stock, the upper bound is every position standalone.
    Solution what_if(const Order& order);
    OrderBounds bounds(const Order& order);
    bool fits(const Order& order, Money limit);
    Solution canonical_what_if(const Order& order) const;
    void fill(const Order& order);

    // New marks: market (the underlying's price and the date) and, for each series in marks
    // that the book holds, its value (quantities are ignored). The stock is marked at the
    // underlying's price. The book is re-solved cold, as after a fill.
    void update_marks(const Market& market, const std::vector<OptionLeg>& marks);

private:
    struct Trial {
        Portfolio portfolio;
        std::unique_ptr<Model> model;
        Solution solution;
        std::vector<double> x;
        bool shape_kept = false;
    };
    Portfolio after(const OptionLeg& order) const;
    Portfolio after_stock(std::int64_t shares) const;
    Portfolio after(const Order& order) const;
    std::optional<Solution> carry(const Order& order) const;
    Solution evaluate(const Order& order);
    Trial price(Portfolio q);
    Solution price_close(int position);
    Solution price_resize(int position, std::int64_t quantity);
    Solution evaluate(const OptionLeg& order);
    Solution run(const Portfolio& q, const Model& m, DualSimplex* simplex, const std::vector<double>* start,
                 std::vector<double>* x, const std::vector<double>* guide, const LpBasis& warm);
    // The pairing s0 of p0 carried over the order to q (p0 after the order).
    Solution carry(const OptionLeg& order, const Portfolio& q, const Portfolio& p0, const Solution& s0) const;
    Money carry_upper(const OptionLeg& order) const;
    std::optional<double> fast_lower_bound(const OptionLeg& order) const;
    bool lp_only_ = false;
    const Solution* carried_ = nullptr;  // during evaluate(): the pairing carried over the order
    void index_model();
    void restore_bounds();
    void reset(Portfolio p);

    Portfolio p_;
    RuleSet r_;
    SolveOptions o_;
    std::unique_ptr<Model> model_;
    std::unique_ptr<DualSimplex> simplex_;  // refers to model_->lp
    Solution s_;
    std::vector<double> x_;  // the model's assignment for s_
    // Built by index_model() for price_resize and O(1) bounds: the columns that use each
    // position, what each row is (0 other, 1 loss, 2 share-size aggregate), cached per-lot
    // standalone costs, and cached residual totals.
    std::vector<std::vector<int>> uses_;
    std::vector<int> loss_column_;     // per group
    std::vector<signed char> row_role_;
    std::vector<int> aggregate_of_;    // per row: its aggregate column, or -1
    std::vector<Money> unit_standalone_;
    std::vector<std::int64_t> residual_lots_;
    std::vector<Money> residual_cost_;
    std::vector<double> root_row_dual_, root_reduced_cost_;
};

// Reads an integer solution (values within 1e-6 of integers) of a model back into
// structures and residuals, without requirements; check_solution fills those.
Solution read_solution(const Model& m, const Portfolio& p, const std::vector<double>& x);

}  // namespace pairing
