"""The ctypes wrapper (python/pairing_solver) against the C interface: the iron condor of
docs/proofs.md ("An iron condor, one contract a leg"), a Book with a multi-leg order, the
command line, and the error path. Standard library only; needs the shared library built
(build/libpairing_c.*, or PAIRING_LIB).

    python3 tests/test_python.py
"""

import io
import json
import sys
import tempfile
from contextlib import redirect_stdout
from decimal import Decimal
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))

from pairing_solver import CALL, PUT, Book, Option, PairingError, Portfolio, greedy, solve  # noqa: E402
from pairing_solver.__main__ import main  # noqa: E402

failures = 0


def check(cond, what):
    global failures
    if not cond:
        failures += 1
        print("failed:", what)


D = Decimal
april = (2026, 4, 17)
condor = Portfolio(
    [
        Option(CALL, D("107.50"), april, -1, D("2.34")),
        Option(CALL, D("115"), april, 1, D("1.07")),
        Option(PUT, D("75"), april, 1, D("0.22")),
        Option(PUT, D("90"), april, -1, D("2.71")),
    ],
    underlying=D("97.29"),
    as_of=(2026, 1, 15),
)

# proofs.md: the whole-contract optimum of this condor is 1,629.00.
s = solve(condor, exact=True)
check(s.total == D("1629"), f"condor total {s.total}")
check(s.optimal and s.proven_gap < 1e-9, "condor proven optimal")
check(sum(x.requirement for x in s.structures) + sum(r.requirement for r in s.residuals) == s.total, "parts add up")
check(len(s.shadow) == 4, "one shadow price per option")
g = greedy(condor)
check(g.total >= s.total, "greedy is never lower")

book = Book(condor, exact=True)
check(book.total == s.total, "book total")
check(len(book.options()) == 4, "book options")
roll = [Option(PUT, D("90"), april, 1, D("2.71")), Option(PUT, D("92.50"), april, -1, D("3.40"))]
w = book.what_if(roll)
lower, upper = book.bounds(roll)
check(lower <= float(w.total) + 1e-6 and upper >= w.total, "bounds hold the what-if")
check(book.fits(roll, w.total) and not book.fits(roll, w.total - D("0.01")), "fits at the what-if")
check(book.total == s.total, "what_if leaves the book alone")
book.fill(roll)
check(book.total == w.total, "fill moves the book to the what-if")
book.update_marks(D("98"), (2026, 1, 16))

try:
    solve(Portfolio([Option(7, D("1"), april, 1, D("1"))], D("1"), (2026, 1, 15)))
    check(False, "a bad option type raises")
except PairingError as e:
    check("option type" in str(e), f"error message: {e}")

doc = {
    "underlying": 97.29,
    "as_of": "2026-01-15",
    "options": [
        {"type": "call", "strike": 107.5, "expiry": "2026-04-17", "quantity": -1, "value": 2.34},
        {"type": "call", "strike": 115, "expiry": "2026-04-17", "quantity": 1, "value": 1.07},
        {"type": "put", "strike": 75, "expiry": "2026-04-17", "quantity": 1, "value": 0.22},
        {"type": "put", "strike": 90, "expiry": "2026-04-17", "quantity": -1, "value": 2.71},
    ],
}
with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
    json.dump(doc, f)
out = io.StringIO()
with redirect_stdout(out):
    main([f.name, "--json"])
Path(f.name).unlink()
check(D(json.loads(out.getvalue())["optimal"]) >= D("1629"), "command line")

print(f"python: {'ok' if failures == 0 else f'{failures} failed'}")
sys.exit(1 if failures else 0)
