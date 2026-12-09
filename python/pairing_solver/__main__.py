"""Command line: python3 -m pairing_solver book.json [--rules rules.toml] [--json]

The book is JSON:
  {"underlying": 100.0, "as_of": "2026-01-15", "stock_shares": 100,
   "options": [{"type": "call", "strike": 105, "expiry": "2026-04-17",
                "quantity": -2, "value": 2.10}, ...]}
Option keys deliverable, style ("american"/"european"), product ("equity",
"narrow_index", "broad_index") and underlying are optional.
"""

import argparse
import json
import sys
import time
from decimal import Decimal

from . import (AMERICAN, BROAD_INDEX, CALL, EQUITY, EUROPEAN, NARROW_INDEX, PUT, Option, Portfolio, greedy,
               solve)


def _date(s):
    y, m, *d = (int(x) for x in s.split("-"))
    return (y, m, d[0] if d else 0)


def _book(doc):
    opts = []
    for o in doc["options"]:
        opts.append(Option(
            {"call": CALL, "put": PUT}[o["type"]], Decimal(str(o["strike"])), _date(o["expiry"]), int(o["quantity"]),
            Decimal(str(o["value"])), o.get("underlying", "XYZ"), int(o.get("deliverable", 100)),
            {"american": AMERICAN, "european": EUROPEAN}[o.get("style", "american")],
            {"equity": EQUITY, "narrow_index": NARROW_INDEX, "broad_index": BROAD_INDEX}[o.get("product", "equity")]))
    return Portfolio(opts, Decimal(str(doc["underlying"])), _date(doc["as_of"]), int(doc.get("stock_shares", 0)))


def main(argv=None):
    ap = argparse.ArgumentParser(prog="pairing_solver", description="Lowest strategy-based margin for a book.")
    ap.add_argument("book", help="JSON book; - reads standard input")
    ap.add_argument("--rules", help="TOML rule file (default: the built-in rule set)")
    ap.add_argument("--json", action="store_true", help="print JSON instead of text")
    args = ap.parse_args(argv)
    doc = json.load(sys.stdin if args.book == "-" else open(args.book))
    p = _book(doc)
    t0 = time.perf_counter()
    s = solve(p, args.rules)
    ms = (time.perf_counter() - t0) * 1000
    g = greedy(p, args.rules)
    if args.json:
        print(json.dumps({
            "all_standalone": str(s.all_standalone), "greedy": str(g.total), "optimal": str(s.total),
            "proven_gap": s.proven_gap, "solve_ms": ms,
            "structures": [{"kind": x.kind, "requirement": str(x.requirement), "legs": x.legs} for x in s.structures],
            "residuals": [{"position": r.position, "quantity": r.quantity, "requirement": str(r.requirement)}
                          for r in s.residuals],
            "shadow": s.shadow}, indent=2))
        return
    saved = g.total - s.total
    print(f"All standalone  {s.all_standalone:>14,.2f}")
    print(f"Greedy          {g.total:>14,.2f}")
    print(f"Optimal         {s.total:>14,.2f}   {saved:,.2f} below greedy"
          + (f" ({saved / g.total:.1%})" if g.total else ""))
    print(f"Proven within {s.proven_gap:.3%} of the best possible, in {ms:.2f} ms")
    def name(pos):
        if pos == -1:
            return "stock"
        o = p.options[pos]
        return f"{o.expiry[0]}-{o.expiry[1]:02d} {o.strike} {'C' if o.type == CALL else 'P'}"
    for x in s.structures:
        legs = ", ".join(f"{q} x {name(pos)}" for pos, q in x.legs)
        print(f"  {x.kind:<18} {x.requirement:>12,.2f}   {legs}")
    for r in s.residuals:
        print(f"  {'standalone':<18} {r.requirement:>12,.2f}   {r.quantity} x {name(r.position)}")


if __name__ == "__main__":
    main()
