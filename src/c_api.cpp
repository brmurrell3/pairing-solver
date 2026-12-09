// The C interface of include/pairing/c_api.h over the C++ library.

#include "pairing/c_api.h"

#include <exception>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "pairing/solver.hpp"

struct pairing_rules {
    pairing::RuleSet r;
};
struct pairing_solution {
    pairing::Solution s;
};
struct pairing_book {
    std::unique_ptr<pairing::Book> b;
};

namespace {

using namespace pairing;

thread_local std::string last_error;

struct Invalid : std::invalid_argument {
    using std::invalid_argument::invalid_argument;
};

template <class F>
pairing_status guard(F&& f) {
    try {
        f();
        last_error.clear();
        return PAIRING_OK;
    } catch (const std::invalid_argument& e) {
        last_error = e.what();
        return PAIRING_INVALID_ARGUMENT;
    } catch (const std::exception& e) {
        last_error = e.what();
        return PAIRING_ERROR;
    } catch (...) {
        last_error = "unknown error";
        return PAIRING_ERROR;
    }
}

template <class T>
const T& need(const T* p, const char* what) {
    if (!p) throw Invalid(std::string(what) + " is null");
    return *p;
}

template <class E>
E as_enum(std::int32_t v, std::int32_t count, const char* what) {
    if (v < 0 || v >= count) throw Invalid(std::string("bad ") + what);
    return static_cast<E>(v);
}

Date date(const pairing_date& d) {
    if (d.year == 0 && d.month == 0 && d.day == 0) return {};
    if (d.month < 1 || d.month > 12 || d.day < 0 || d.day > 31) throw Invalid("bad date");
    return {d.year, d.month, d.day};
}

pairing_date c_date(const Date& d) { return {d.year, d.month, d.day}; }

OptionLeg leg(const pairing_option_leg& c) {
    OptionLeg l;
    l.option.underlying = c.underlying ? c.underlying : "";
    l.option.product = as_enum<ProductClass>(c.product, 3, "product");
    l.option.type = as_enum<OptionType>(c.type, 2, "option type");
    l.option.style = as_enum<Style>(c.style, 2, "style");
    l.option.listing = as_enum<Listing>(c.listing, 2, "listing");
    l.option.strike = Money::from_micros(c.strike_micros);
    l.option.expiry = date(c.expiry);
    l.option.deliverable = c.deliverable == 0 ? 100 : c.deliverable;
    if (l.option.deliverable < 0) throw Invalid("negative deliverable");
    l.quantity = c.quantity;
    l.value = Money::from_micros(c.value_micros);
    return l;
}

Portfolio portfolio(const pairing_portfolio& c) {
    if (c.option_count > 0 && !c.options) throw Invalid("options is null");
    Portfolio p;
    for (std::size_t i = 0; i < c.option_count; ++i) p.options.push_back(leg(c.options[i]));
    p.stock.shares = c.stock_shares;
    p.stock.price = Money::from_micros(c.stock_price_micros);
    p.market.underlying = Money::from_micros(c.underlying_micros);
    p.market.as_of = date(c.as_of);
    return p;
}

SolveOptions options(const pairing_options* c) {
    SolveOptions o;
    if (!c) return o;
    if (c->rel_gap < 0) throw Invalid("negative rel_gap");
    if (c->rel_gap > 0) o.rel_gap = c->rel_gap;
    if (c->exact) o.rel_gap = 0;
    if (c->node_limit < 0 || c->lots_per_contract < 0) throw Invalid("negative limit");
    if (c->node_limit > 0) o.node_limit = c->node_limit;
    if (c->lots_per_contract > 0) o.lots_per_contract = c->lots_per_contract;
    return o;
}

Order order(const pairing_option_leg* legs, std::size_t n, std::int64_t shares) {
    if (n > 0 && !legs) throw Invalid("legs is null");
    Order o;
    for (std::size_t i = 0; i < n; ++i) o.options.push_back(leg(legs[i]));
    o.stock_shares = shares;
    return o;
}

}  // namespace

extern "C" {

const char* pairing_last_error(void) { return last_error.c_str(); }

pairing_status pairing_rules_default(pairing_rules** out) {
    return guard([&] {
        need(out, "out");
        *out = new pairing_rules{};
    });
}

pairing_status pairing_rules_load(const char* path, pairing_rules** out) {
    return guard([&] {
        need(out, "out");
        need(path, "path");
#ifdef PAIRING_HAS_TOML
        *out = new pairing_rules{load_rules(path)};
#else
        throw std::runtime_error("built without toml++ (PAIRING_ENABLE_TOML=OFF)");
#endif
    });
}

void pairing_rules_free(pairing_rules* rules) { delete rules; }

pairing_status pairing_solve(const pairing_portfolio* p, const pairing_rules* r, const pairing_options* o,
                             pairing_solution** out) {
    return guard([&] {
        need(out, "out");
        *out = new pairing_solution{solve(portfolio(need(p, "portfolio")), need(r, "rules").r, options(o))};
    });
}

pairing_status pairing_greedy(const pairing_portfolio* p, const pairing_rules* r, pairing_solution** out) {
    return guard([&] {
        need(out, "out");
        *out = new pairing_solution{greedy(portfolio(need(p, "portfolio")), need(r, "rules").r)};
    });
}

void pairing_solution_free(pairing_solution* s) { delete s; }

int64_t pairing_solution_total(const pairing_solution* s) { return s ? s->s.total.micros() : 0; }
int64_t pairing_solution_all_standalone(const pairing_solution* s) { return s ? s->s.all_standalone.micros() : 0; }
double pairing_solution_bound(const pairing_solution* s) { return s ? s->s.bound : 0; }
double pairing_solution_proven_gap(const pairing_solution* s) { return s ? s->s.proven_gap : 0; }
int32_t pairing_solution_optimal(const pairing_solution* s) { return s && s->s.status == MipStatus::optimal; }
size_t pairing_solution_structure_count(const pairing_solution* s) { return s ? s->s.structures.size() : 0; }

pairing_status pairing_solution_structure(const pairing_solution* s, size_t i, const char** kind,
                                          int64_t* requirement_micros, size_t* leg_count) {
    return guard([&] {
        const Solution& sol = need(s, "solution").s;
        if (i >= sol.structures.size()) throw Invalid("structure index out of range");
        const Structure& st = sol.structures[i];
        if (kind) *kind = kind_name(st.kind);
        if (requirement_micros) *requirement_micros = st.requirement.total().micros();
        if (leg_count) *leg_count = st.legs.size();
    });
}

pairing_status pairing_solution_structure_leg(const pairing_solution* s, size_t i, size_t leg, int32_t* position,
                                              int64_t* quantity) {
    return guard([&] {
        const Solution& sol = need(s, "solution").s;
        if (i >= sol.structures.size() || leg >= sol.structures[i].legs.size()) throw Invalid("index out of range");
        const StructureLeg& l = sol.structures[i].legs[leg];
        if (position) *position = l.position;
        if (quantity) *quantity = l.quantity;
    });
}

size_t pairing_solution_residual_count(const pairing_solution* s) { return s ? s->s.residuals.size() : 0; }

pairing_status pairing_solution_residual(const pairing_solution* s, size_t i, int32_t* position, int64_t* quantity,
                                         int64_t* requirement_micros) {
    return guard([&] {
        const Solution& sol = need(s, "solution").s;
        if (i >= sol.residuals.size()) throw Invalid("residual index out of range");
        const Residual& r = sol.residuals[i];
        if (position) *position = r.leg.position;
        if (quantity) *quantity = r.leg.quantity;
        if (requirement_micros) *requirement_micros = r.requirement.total().micros();
    });
}

pairing_status pairing_solution_shadow(const pairing_solution* s, int32_t position, double* dollars) {
    return guard([&] {
        const Solution& sol = need(s, "solution").s;
        need(dollars, "dollars");
        if (position == stock_position) {
            *dollars = sol.shadow_stock;
            return;
        }
        if (position < 0 || static_cast<std::size_t>(position) >= sol.shadow_options.size())
            throw Invalid("position out of range");
        *dollars = sol.shadow_options[position];
    });
}

pairing_status pairing_book_create(const pairing_portfolio* p, const pairing_rules* r, const pairing_options* o,
                                   pairing_book** out) {
    return guard([&] {
        need(out, "out");
        auto b = std::make_unique<Book>(portfolio(need(p, "portfolio")), need(r, "rules").r, options(o));
        *out = new pairing_book{std::move(b)};
    });
}

void pairing_book_free(pairing_book* book) { delete book; }

int64_t pairing_book_total(const pairing_book* book) { return book ? book->b->solution().total.micros() : 0; }

size_t pairing_book_option_count(const pairing_book* book) { return book ? book->b->portfolio().options.size() : 0; }

pairing_status pairing_book_option(const pairing_book* book, size_t i, pairing_option_leg* out) {
    return guard([&] {
        const auto& opts = need(book, "book").b->portfolio().options;
        need(out, "out");
        if (i >= opts.size()) throw Invalid("option index out of range");
        const OptionLeg& l = opts[i];
        *out = {l.option.underlying.c_str(),
                static_cast<int32_t>(l.option.product),
                static_cast<int32_t>(l.option.type),
                static_cast<int32_t>(l.option.style),
                static_cast<int32_t>(l.option.listing),
                l.option.strike.micros(),
                c_date(l.option.expiry),
                l.option.deliverable,
                l.quantity,
                l.value.micros()};
    });
}

pairing_status pairing_book_what_if(pairing_book* book, const pairing_option_leg* legs, size_t n, int64_t shares,
                                    pairing_solution** out) {
    return guard([&] {
        need(out, "out");
        *out = new pairing_solution{need(book, "book").b->what_if(order(legs, n, shares))};
    });
}

pairing_status pairing_book_bounds(pairing_book* book, const pairing_option_leg* legs, size_t n, int64_t shares,
                                   double* lower_dollars, int64_t* upper_micros) {
    return guard([&] {
        const Book::OrderBounds b = need(book, "book").b->bounds(order(legs, n, shares));
        if (lower_dollars) *lower_dollars = b.lower;
        if (upper_micros) *upper_micros = b.upper.micros();
    });
}

pairing_status pairing_book_fits(pairing_book* book, const pairing_option_leg* legs, size_t n, int64_t shares,
                                 int64_t limit_micros, int32_t* fits) {
    return guard([&] {
        need(fits, "fits");
        *fits = need(book, "book").b->fits(order(legs, n, shares), Money::from_micros(limit_micros));
    });
}

pairing_status pairing_book_fill(pairing_book* book, const pairing_option_leg* legs, size_t n, int64_t shares) {
    return guard([&] { need(book, "book").b->fill(order(legs, n, shares)); });
}

pairing_status pairing_book_update_marks(pairing_book* book, int64_t underlying_micros, pairing_date as_of,
                                         const pairing_option_leg* marks, size_t n) {
    return guard([&] {
        Book& b = *need(book, "book").b;
        if (n > 0 && !marks) throw Invalid("marks is null");
        Market m;
        m.underlying = Money::from_micros(underlying_micros);
        m.as_of = date(as_of);
        std::vector<OptionLeg> legs;
        for (std::size_t i = 0; i < n; ++i) legs.push_back(leg(marks[i]));
        b.update_marks(m, legs);
    });
}

}  // extern "C"
