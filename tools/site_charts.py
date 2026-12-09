"""Draws the project page's three charts from docs/benchmarks.md, so every number on them
is one the benchmark run printed. Standard library only.

    python3 tools/site_charts.py docs/benchmarks.md <output directory>

Writes orders.svg (pre-trade order times), highs.svg (speedup over HiGHS at a matched 1%
gap) and savings.svg (greedy's excess over the solver). The SVGs are drawn for a white
card, like the page's other diagrams.
"""

import math
import re
import sys
from pathlib import Path

INK, INK2, GRID = "#191919", "#666666", "#e4e4e4"
BLUE, ORANGE = "#257de0", "#f47230"
FONT = "-apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif"


def tables(text):
    """Every markdown table under its nearest heading: {heading: [row dicts]}."""
    out, heading, header = {}, None, None
    for line in text.splitlines():
        if line.startswith("#"):
            heading, header = line.lstrip("#").strip(), None
        elif line.startswith("|") and heading:
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if header is None:
                header = cells
            elif not set(line) <= set("|-: "):
                # Repeated column names (median, max) get the previous name as a prefix.
                keys, last = [], ""
                for h in header:
                    keys.append(h if h not in keys else f"{last} {h}")
                    last = h.split(":")[0]
                out.setdefault(heading, []).append(dict(zip(keys, cells)))
        else:
            header = None
    return out


def ms(s):
    v, unit = s.split()
    return float(v) * (1000 if unit == "s" else 1)


def svg(w, h, body):
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" font-family="{FONT}" '
            f'font-size="13" fill="{INK}">\n<rect width="{w}" height="{h}" fill="#fff"/>\n{body}</svg>\n')


def esc(s):
    return s.replace("&", "&amp;").replace("<", "&lt;")


def orders_chart(rows):
    kinds = ["resize", "new series", "close", "4 resizes", "roll", "new condor"]
    sizes = [("1000", "1,000 series", BLUE, -7), ("5000", "5,000 series", ORANGE, 7)]
    data = {(r["Book"], r["Order"]): (ms(r["Median"]), ms(r["p99"])) for r in rows}
    W, L, R, T, rowh = 720, 120, 24, 70, 44
    H = T + rowh * len(kinds) + 60
    lo, hi = 1.0, 200.0
    X = lambda v: L + (math.log10(v) - math.log10(lo)) / (math.log10(hi) - math.log10(lo)) * (W - L - R)
    b = [f'<text x="20" y="26" font-weight="600">Pricing one order on a held book: median to p99</text>',
         f'<text x="20" y="46" fill="{INK2}" font-size="12">Milliseconds, log scale. Apple M3 Max, one thread. '
         f'Dot: median. Bar end: 99th percentile.</text>']
    for t in [1, 2, 5, 10, 20, 50, 100, 200]:
        b.append(f'<line x1="{X(t):.1f}" y1="{T - 6}" x2="{X(t):.1f}" y2="{T + rowh * len(kinds)}" stroke="{GRID}"/>')
        b.append(f'<text x="{X(t):.1f}" y="{T + rowh * len(kinds) + 18}" text-anchor="middle" fill="{INK2}" font-size="12">{t}</text>')
    b.append(f'<line x1="{X(50):.1f}" y1="{T - 14}" x2="{X(50):.1f}" y2="{T + rowh * len(kinds)}" stroke="{INK2}" stroke-dasharray="4 3"/>')
    b.append(f'<text x="{X(50) + 4:.1f}" y="{T - 16}" fill="{INK2}" font-size="12">50 ms target</text>')
    for i, k in enumerate(kinds):
        y = T + rowh * i + rowh / 2
        b.append(f'<text x="{L - 12}" y="{y + 4:.1f}" text-anchor="end">{esc(k)}</text>')
        for key, _, color, dy in sizes:
            med, p99 = data[(key, k)]
            b.append(f'<line x1="{X(med):.1f}" y1="{y + dy:.1f}" x2="{X(p99):.1f}" y2="{y + dy:.1f}" stroke="{color}" stroke-width="4" stroke-linecap="round"/>')
            b.append(f'<circle cx="{X(med):.1f}" cy="{y + dy:.1f}" r="5" fill="{color}" stroke="#fff" stroke-width="2"/>')
    ly = H - 12
    b.append(f'<circle cx="{L + 6}" cy="{ly - 4}" r="5" fill="{BLUE}"/><text x="{L + 16}" y="{ly}">1,000-series book</text>')
    b.append(f'<circle cx="{L + 166}" cy="{ly - 4}" r="5" fill="{ORANGE}"/><text x="{L + 176}" y="{ly}">5,000-series book</text>')
    return svg(W, H, "\n".join(b) + "\n")


def bars_chart(title, subtitle, items, fmt, top):
    """Horizontal bars, one series: items are (label, value)."""
    W, L, R, T, rowh = 720, 200, 70, 64, 34
    H = T + rowh * len(items) + 16
    X = lambda v: L + v / top * (W - L - R)
    b = [f'<text x="20" y="26" font-weight="600">{esc(title)}</text>',
         f'<text x="20" y="46" fill="{INK2}" font-size="12">{esc(subtitle)}</text>']
    for i, (label, v) in enumerate(items):
        y = T + rowh * i
        b.append(f'<text x="{L - 12}" y="{y + rowh / 2 + 4:.1f}" text-anchor="end">{esc(label)}</text>')
        b.append(f'<rect x="{L}" y="{y + 7}" width="{max(X(v) - L, 2):.1f}" height="{rowh - 14}" rx="4" fill="{BLUE}"/>')
        b.append(f'<text x="{X(v) + 6:.1f}" y="{y + rowh / 2 + 4:.1f}" fill="{INK}">{fmt(v)}</text>')
    b.append(f'<line x1="{L}" y1="{T}" x2="{L}" y2="{T + rowh * len(items)}" stroke="{INK2}"/>')
    return svg(W, H, "\n".join(b) + "\n")


def main():
    src, out = Path(sys.argv[1]), Path(sys.argv[2])
    t = tables(src.read_text())
    orders = [r for r in t["Pre-trade check"] if r["Book"] in ("1000", "5000")]
    (out / "orders.svg").write_text(orders_chart(orders))

    highs = []
    for r in t["Both stopping at 1%"]:
        name = r["Books"].replace("market maker, ", "").replace(" series", "")
        label = "retail books" if name == "retail" else f"{int(name):,} series"
        highs.append((label, float(r["Speedup: median"].rstrip("x"))))
    (out / "highs.svg").write_text(bars_chart(
        "Speedup over HiGHS, both stopping within 1% of optimal",
        "Median of HiGHS's time over the solver's. Retail books, then market-maker books by size. One thread.",
        highs, lambda v: f"{v:g}x", 35))

    names = {"retail": "retail", "adjusted": "adjusted deliverables", "market_maker": "market maker",
             "adversarial": "adversarial (constructed)"}
    sav = [(names[r["Family"]], float(r["Greedy excess: mean"].rstrip("%"))) for r in t["Savings against greedy"]]
    sav.sort(key=lambda x: x[0].startswith("adversarial"))
    (out / "savings.svg").write_text(bars_chart(
        "How much lower the optimum is than a greedy pairing",
        "Mean over each family's books of (greedy - optimum) / greedy. Exact solves, default rule set.",
        sav, lambda v: f"{v:.1f}%", 45))


if __name__ == "__main__":
    main()
