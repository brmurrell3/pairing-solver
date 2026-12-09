// WebAssembly entry point for the browser playground. One call takes a book as a plain JS
// object and returns the optimal pairing, the greedy baseline and the LP bound. Embind's
// val reads the object directly, so no JSON parser is linked in.
#include <chrono>
#include <exception>
#include <string>

#include <emscripten/bind.h>
#include <emscripten/val.h>

#include "pairing/solver.hpp"

using emscripten::val;
using namespace pairing;

namespace {

std::string str(const val& v, const char* key, const char* fallback) {
    val x = v[key];
    return x.isUndefined() ? fallback : x.as<std::string>();
}

OptionLeg leg(const val& o, const std::string& underlying, ProductClass product) {
    OptionLeg l;
    l.option.underlying = underlying;
    l.option.product = product;
    const std::string type = o["type"].as<std::string>();
    if (type != "call" && type != "put") throw std::invalid_argument("type must be call or put");
    l.option.type = type == "call" ? OptionType::call : OptionType::put;
    l.option.strike = Money::dollars(o["strike"].as<double>());
    l.option.expiry = Date::parse(o["expiry"].as<std::string>());
    l.option.style = str(o, "style", "american") == "european" ? Style::european : Style::american;
    if (!o["deliverable"].isUndefined()) l.option.deliverable = o["deliverable"].as<std::int64_t>();
    l.quantity = o["quantity"].as<std::int64_t>();
    l.value = Money::dollars(o["value"].as<double>());
    return l;
}

ProductClass product(const std::string& s) {
    if (s == "equity") return ProductClass::equity;
    if (s == "narrow_index") return ProductClass::narrow_index;
    if (s == "broad_index") return ProductClass::broad_index;
    throw std::invalid_argument("product must be equity, narrow_index or broad_index");
}

val money(Money m) { return val(static_cast<double>(m.micros()) / Money::per_dollar); }

val legs(const std::vector<StructureLeg>& ls) {
    val a = val::array();
    for (const StructureLeg& l : ls) {
        val x = val::object();
        x.set("position", l.position);
        x.set("quantity", static_cast<double>(l.quantity));
        a.call<void>("push", x);
    }
    return a;
}

val solve_js(val in) {
    try {
        Portfolio p;
        const std::string underlying = str(in, "underlying_symbol", "XYZ");
        const ProductClass pc = product(str(in, "product", "equity"));
        p.market.underlying = Money::dollars(in["underlying"].as<double>());
        p.market.as_of = Date::parse(in["as_of"].as<std::string>());
        if (!in["stock_shares"].isUndefined()) p.stock.shares = in["stock_shares"].as<std::int64_t>();
        p.stock.price = p.market.underlying;
        const val opts = in["options"];
        const int n = opts["length"].as<int>();
        for (int i = 0; i < n; ++i) p.options.push_back(leg(opts[i], underlying, pc));

        RuleSet r;
        const std::string basis = str(in, "basis", "maintenance");
        r.basis = basis == "initial" ? Basis::initial : Basis::maintenance;
        const std::string er = str(in, "expiry_rule", "pairwise");
        r.expiry_rule = er == "same_expiry" ? ExpiryRule::same_expiry
                        : er == "nearest_long" ? ExpiryRule::nearest_long
                                               : ExpiryRule::pairwise;
        SolveOptions so;
        if (!in["rel_gap"].isUndefined()) so.rel_gap = in["rel_gap"].as<double>();

        const auto t0 = std::chrono::steady_clock::now();
        Solution s = solve(p, r, so);
        const double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
        const Solution g = greedy(p, r, so);

        val out = val::object();
        out.set("total", money(s.total));
        out.set("all_standalone", money(s.all_standalone));
        out.set("greedy", money(g.total));
        out.set("lp_bound", s.lp_bound);
        out.set("bound", s.bound);
        out.set("proven_gap", s.proven_gap);
        out.set("optimal", s.status == MipStatus::optimal);
        out.set("solve_ms", ms);
        out.set("rows", s.rows);
        out.set("columns", s.columns);
        out.set("nodes", s.nodes);
        val st = val::array();
        for (const Structure& x : s.structures) {
            val o = val::object();
            o.set("kind", std::string(kind_name(x.kind)));
            o.set("requirement", money(x.requirement.total()));
            o.set("legs", legs(x.legs));
            st.call<void>("push", o);
        }
        out.set("structures", st);
        val rs = val::array();
        for (const Residual& x : s.residuals) {
            val o = val::object();
            o.set("position", x.leg.position);
            o.set("quantity", static_cast<double>(x.leg.quantity));
            o.set("requirement", money(x.requirement.total()));
            rs.call<void>("push", o);
        }
        out.set("residuals", rs);
        return out;
    } catch (const std::exception& e) {
        val out = val::object();
        out.set("error", std::string(e.what()));
        return out;
    }
}

}  // namespace

EMSCRIPTEN_BINDINGS(pairing) { emscripten::function("solve", &solve_js); }
