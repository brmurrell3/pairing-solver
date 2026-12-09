"""A thin ctypes wrapper over the C interface (include/pairing/c_api.h).

Standard library only. Money crosses as integer millionths of a dollar and comes back as
Decimal, so totals are exact. The shared library is found from PAIRING_LIB, else in
../../build next to this file.
"""

import ctypes
import os
import sys
from dataclasses import dataclass, field
from decimal import Decimal
from pathlib import Path
from typing import List, Optional, Sequence, Tuple

__all__ = ["Option", "Portfolio", "Structure", "Residual", "Solution", "Book", "solve", "greedy", "PairingError"]

CALL, PUT = 0, 1
AMERICAN, EUROPEAN = 0, 1
EQUITY, NARROW_INDEX, BROAD_INDEX = 0, 1, 2
LISTED, OTC = 0, 1

_MICROS = 1_000_000


def _micros(dollars) -> int:
    return int((Decimal(str(dollars)) * _MICROS).to_integral_value())


def _dollars(micros: int) -> Decimal:
    return Decimal(micros) / _MICROS


class _Date(ctypes.Structure):
    _fields_ = [("year", ctypes.c_int32), ("month", ctypes.c_int32), ("day", ctypes.c_int32)]


class _Leg(ctypes.Structure):
    _fields_ = [
        ("underlying", ctypes.c_char_p),
        ("product", ctypes.c_int32),
        ("type", ctypes.c_int32),
        ("style", ctypes.c_int32),
        ("listing", ctypes.c_int32),
        ("strike_micros", ctypes.c_int64),
        ("expiry", _Date),
        ("deliverable", ctypes.c_int64),
        ("quantity", ctypes.c_int64),
        ("value_micros", ctypes.c_int64),
    ]


class _Portfolio(ctypes.Structure):
    _fields_ = [
        ("options", ctypes.POINTER(_Leg)),
        ("option_count", ctypes.c_size_t),
        ("stock_shares", ctypes.c_int64),
        ("stock_price_micros", ctypes.c_int64),
        ("underlying_micros", ctypes.c_int64),
        ("as_of", _Date),
    ]


class _Options(ctypes.Structure):
    _fields_ = [
        ("rel_gap", ctypes.c_double),
        ("node_limit", ctypes.c_int64),
        ("lots_per_contract", ctypes.c_int64),
        ("exact", ctypes.c_int32),
    ]


def _load():
    names = {"darwin": "libpairing_c.dylib", "win32": "pairing_c.dll"}
    name = names.get(sys.platform, "libpairing_c.so")
    path = os.environ.get("PAIRING_LIB") or str(Path(__file__).resolve().parents[2] / "build" / name)
    lib = ctypes.CDLL(path)
    P = ctypes.POINTER
    vp = ctypes.c_void_p
    sigs = {
        "pairing_last_error": (ctypes.c_char_p, []),
        "pairing_rules_default": (ctypes.c_int, [P(vp)]),
        "pairing_rules_load": (ctypes.c_int, [ctypes.c_char_p, P(vp)]),
        "pairing_rules_free": (None, [vp]),
        "pairing_solve": (ctypes.c_int, [P(_Portfolio), vp, P(_Options), P(vp)]),
        "pairing_greedy": (ctypes.c_int, [P(_Portfolio), vp, P(vp)]),
        "pairing_solution_free": (None, [vp]),
        "pairing_solution_total": (ctypes.c_int64, [vp]),
        "pairing_solution_all_standalone": (ctypes.c_int64, [vp]),
        "pairing_solution_bound": (ctypes.c_double, [vp]),
        "pairing_solution_proven_gap": (ctypes.c_double, [vp]),
        "pairing_solution_optimal": (ctypes.c_int32, [vp]),
        "pairing_solution_structure_count": (ctypes.c_size_t, [vp]),
        "pairing_solution_structure": (
            ctypes.c_int,
            [vp, ctypes.c_size_t, P(ctypes.c_char_p), P(ctypes.c_int64), P(ctypes.c_size_t)],
        ),
        "pairing_solution_structure_leg": (
            ctypes.c_int,
            [vp, ctypes.c_size_t, ctypes.c_size_t, P(ctypes.c_int32), P(ctypes.c_int64)],
        ),
        "pairing_solution_residual_count": (ctypes.c_size_t, [vp]),
        "pairing_solution_residual": (
            ctypes.c_int,
            [vp, ctypes.c_size_t, P(ctypes.c_int32), P(ctypes.c_int64), P(ctypes.c_int64)],
        ),
        "pairing_solution_shadow": (ctypes.c_int, [vp, ctypes.c_int32, P(ctypes.c_double)]),
        "pairing_book_create": (ctypes.c_int, [P(_Portfolio), vp, P(_Options), P(vp)]),
        "pairing_book_free": (None, [vp]),
        "pairing_book_total": (ctypes.c_int64, [vp]),
        "pairing_book_option_count": (ctypes.c_size_t, [vp]),
        "pairing_book_option": (ctypes.c_int, [vp, ctypes.c_size_t, P(_Leg)]),
        "pairing_book_what_if": (ctypes.c_int, [vp, P(_Leg), ctypes.c_size_t, ctypes.c_int64, P(vp)]),
        "pairing_book_bounds": (
            ctypes.c_int,
            [vp, P(_Leg), ctypes.c_size_t, ctypes.c_int64, P(ctypes.c_double), P(ctypes.c_int64)],
        ),
        "pairing_book_fits": (
            ctypes.c_int,
            [vp, P(_Leg), ctypes.c_size_t, ctypes.c_int64, ctypes.c_int64, P(ctypes.c_int32)],
        ),
        "pairing_book_fill": (ctypes.c_int, [vp, P(_Leg), ctypes.c_size_t, ctypes.c_int64]),
        "pairing_book_update_marks": (ctypes.c_int, [vp, ctypes.c_int64, _Date, P(_Leg), ctypes.c_size_t]),
    }
    for fn, (res, args) in sigs.items():
        f = getattr(lib, fn)
        f.restype = res
        f.argtypes = args
    return lib


_lib = _load()


class PairingError(Exception):
    pass


def _check(status: int) -> None:
    if status != 0:
        raise PairingError(_lib.pairing_last_error().decode())


@dataclass
class Option:
    """One series and its position: quantity in contracts (negative short), dollars per unit."""

    type: int
    strike: Decimal
    expiry: Tuple[int, int, int]
    quantity: int
    value: Decimal
    underlying: str = "XYZ"
    deliverable: int = 100
    style: int = AMERICAN
    product: int = EQUITY
    listing: int = LISTED

    def _c(self, keep: list) -> _Leg:
        u = self.underlying.encode()
        keep.append(u)
        return _Leg(u, self.product, self.type, self.style, self.listing, _micros(self.strike),
                    _Date(*self.expiry), self.deliverable, self.quantity, _micros(self.value))


@dataclass
class Portfolio:
    options: List[Option]
    underlying: Decimal
    as_of: Tuple[int, int, int]
    stock_shares: int = 0
    stock_price: Optional[Decimal] = None


@dataclass
class Structure:
    kind: str
    requirement: Decimal
    legs: List[Tuple[int, int]]  # (position, lots or shares); position -1 is the stock


@dataclass
class Residual:
    position: int
    quantity: int
    requirement: Decimal


@dataclass
class Solution:
    total: Decimal
    all_standalone: Decimal
    bound: float
    proven_gap: float
    optimal: bool
    structures: List[Structure] = field(default_factory=list)
    residuals: List[Residual] = field(default_factory=list)
    shadow: List[float] = field(default_factory=list)  # per option position, dollars per contract


def _legs(options: Sequence[Option]):
    keep: list = []
    arr = (_Leg * max(1, len(options)))(*[o._c(keep) for o in options])
    return arr, keep


def _portfolio(p: Portfolio):
    arr, keep = _legs(p.options)
    price = p.stock_price if p.stock_price is not None else p.underlying
    c = _Portfolio(arr, len(p.options), p.stock_shares, _micros(price), _micros(p.underlying), _Date(*p.as_of))
    return c, (arr, keep)


def _options(rel_gap: Optional[float], exact: bool) -> _Options:
    return _Options(rel_gap or 0.0, 0, 0, 1 if exact else 0)


def _solution(handle: ctypes.c_void_p, positions: int) -> Solution:
    try:
        s = Solution(
            _dollars(_lib.pairing_solution_total(handle)),
            _dollars(_lib.pairing_solution_all_standalone(handle)),
            _lib.pairing_solution_bound(handle),
            _lib.pairing_solution_proven_gap(handle),
            bool(_lib.pairing_solution_optimal(handle)),
        )
        for i in range(_lib.pairing_solution_structure_count(handle)):
            kind, req, n = ctypes.c_char_p(), ctypes.c_int64(), ctypes.c_size_t()
            _check(_lib.pairing_solution_structure(handle, i, ctypes.byref(kind), ctypes.byref(req), ctypes.byref(n)))
            legs = []
            for k in range(n.value):
                pos, q = ctypes.c_int32(), ctypes.c_int64()
                _check(_lib.pairing_solution_structure_leg(handle, i, k, ctypes.byref(pos), ctypes.byref(q)))
                legs.append((pos.value, q.value))
            s.structures.append(Structure(kind.value.decode(), _dollars(req.value), legs))
        for i in range(_lib.pairing_solution_residual_count(handle)):
            pos, q, req = ctypes.c_int32(), ctypes.c_int64(), ctypes.c_int64()
            _check(_lib.pairing_solution_residual(handle, i, ctypes.byref(pos), ctypes.byref(q), ctypes.byref(req)))
            s.residuals.append(Residual(pos.value, q.value, _dollars(req.value)))
        for i in range(positions):
            d = ctypes.c_double()
            if _lib.pairing_solution_shadow(handle, i, ctypes.byref(d)) == 0:
                s.shadow.append(d.value)
        return s
    finally:
        _lib.pairing_solution_free(handle)


class _Rules:
    def __init__(self, path: Optional[str] = None):
        self.handle = ctypes.c_void_p()
        if path is None:
            _check(_lib.pairing_rules_default(ctypes.byref(self.handle)))
        else:
            _check(_lib.pairing_rules_load(path.encode(), ctypes.byref(self.handle)))

    def __del__(self):
        if getattr(self, "handle", None):
            _lib.pairing_rules_free(self.handle)


def solve(p: Portfolio, rules: Optional[str] = None, rel_gap: Optional[float] = None, exact: bool = False) -> Solution:
    """The lowest requirement. rules: a TOML rule file, or None for the defaults."""
    r = _Rules(rules)
    c, keep = _portfolio(p)
    out = ctypes.c_void_p()
    _check(_lib.pairing_solve(ctypes.byref(c), r.handle, ctypes.byref(_options(rel_gap, exact)), ctypes.byref(out)))
    return _solution(out, len(p.options))


def greedy(p: Portfolio, rules: Optional[str] = None) -> Solution:
    """The greedy baseline, for comparison."""
    r = _Rules(rules)
    c, keep = _portfolio(p)
    out = ctypes.c_void_p()
    _check(_lib.pairing_greedy(ctypes.byref(c), r.handle, ctypes.byref(out)))
    return _solution(out, len(p.options))


class Book:
    """A pre-trade check: the book solved once, orders priced from its optimum.

    An order is a list of Option legs (quantity: contracts bought, negative sold; value: the
    series' new mark) plus stock shares, filled together. Solutions index into options().
    """

    def __init__(self, p: Portfolio, rules: Optional[str] = None, rel_gap: Optional[float] = None,
                 exact: bool = False):
        self._rules = _Rules(rules)
        self.handle = ctypes.c_void_p()
        c, keep = _portfolio(p)
        _check(_lib.pairing_book_create(ctypes.byref(c), self._rules.handle, ctypes.byref(_options(rel_gap, exact)),
                                        ctypes.byref(self.handle)))

    def __del__(self):
        if getattr(self, "handle", None):
            _lib.pairing_book_free(self.handle)

    @property
    def total(self) -> Decimal:
        return _dollars(_lib.pairing_book_total(self.handle))

    def options(self) -> List[Option]:
        out = []
        for i in range(_lib.pairing_book_option_count(self.handle)):
            leg = _Leg()
            _check(_lib.pairing_book_option(self.handle, i, ctypes.byref(leg)))
            out.append(Option(leg.type, _dollars(leg.strike_micros), (leg.expiry.year, leg.expiry.month, leg.expiry.day),
                              leg.quantity, _dollars(leg.value_micros), leg.underlying.decode(), leg.deliverable,
                              leg.style, leg.product, leg.listing))
        return out

    def what_if(self, legs: Sequence[Option] = (), stock_shares: int = 0) -> Solution:
        arr, keep = _legs(legs)
        out = ctypes.c_void_p()
        _check(_lib.pairing_book_what_if(self.handle, arr, len(legs), stock_shares, ctypes.byref(out)))
        return _solution(out, 0)

    def bounds(self, legs: Sequence[Option] = (), stock_shares: int = 0) -> Tuple[float, Decimal]:
        arr, keep = _legs(legs)
        lower, upper = ctypes.c_double(), ctypes.c_int64()
        _check(_lib.pairing_book_bounds(self.handle, arr, len(legs), stock_shares, ctypes.byref(lower),
                                        ctypes.byref(upper)))
        return lower.value, _dollars(upper.value)

    def fits(self, legs: Sequence[Option], limit, stock_shares: int = 0) -> bool:
        arr, keep = _legs(legs)
        ok = ctypes.c_int32()
        _check(_lib.pairing_book_fits(self.handle, arr, len(legs), stock_shares, _micros(limit), ctypes.byref(ok)))
        return bool(ok.value)

    def fill(self, legs: Sequence[Option] = (), stock_shares: int = 0) -> None:
        arr, keep = _legs(legs)
        _check(_lib.pairing_book_fill(self.handle, arr, len(legs), stock_shares))

    def update_marks(self, underlying, as_of: Tuple[int, int, int], marks: Sequence[Option] = ()) -> None:
        arr, keep = _legs(marks)
        _check(_lib.pairing_book_update_marks(self.handle, _micros(underlying), _Date(*as_of), arr, len(marks)))
