# Plan

**Current status (2026-12-09):** Phases 0 to 3 done. Phase 4: the proofs, the integrality counterexamples, the dynamic program and the hardness results are written (proofs.md); what is still open is listed under Phase 4. Phase 5: the code is public, latest release v1.3.0. Phases 6 to 10 (pre-trade speed, determinism, multi-leg orders, the C interface) done: on the Mac, a 1,000-series book solves cold in 24 ms and every one- or several-leg order benchmarked prices in at most 37 ms (p99 7 to 10 ms except rolls and new condors); at 5,000 series the cold solve takes 0.65 s and orders 21 to 56 ms median.

## Decisions

- **Language (2026-11-25):** C++20 core behind a small C interface. Java calls it through the Foreign Function & Memory API; Python through ctypes for analysis.
- **Solver (2026-11-25):** the project writes its own solver (spec §3.4). HiGHS is used only in tests, as an independent oracle, and is never shipped.

## Phase 0: specification (done 2026-11-25)

- **Docs:** spec, rules catalog with paragraph citations, and sources with their access status.
- **Fixtures:** eight Cboe worked examples in `data/fixtures/cboe_manual.toml`. An independent script recomputed every netted value, maximum loss, requirement and validity flag, and all eight match.
- **Structure checks:** the strike-walk payoff formula, exact evaluation at strikes, and the suffix pairing condition held on 3,000 random portfolios (spec §3.1).
- **Checks to rerun:** `tools/check_fixtures.py` and `tools/check_structure.py` (commands in CLAUDE.md).

## Inputs still open

1. **Q1 in rules.md:** where the recollection of two-decimal partial contracts comes from. The grid is a policy until this is answered.
2. **Papers:** the three Matsypura and Timkovsky papers are in `refs/` and read (2026-11-26; sources.md). Rudd and Schroeder (1982) is still missing: paywalled, needs a library copy.
3. **Toolchain:** compiler and TOML parser confirmed 2026-11-25 (Apple clang 21, CMake 4.4, toml++ 3.4.0 from Homebrew). No test framework is installed; Phase 1 uses a small harness in `tests/check.hpp`. Still open: HiGHS as a test-only dependency (Phase 2).

## Phase 1: rule engine (done 2026-11-25)

Compute requirements; no optimization yet.

- **Types:**
  - instrument, position and market data;
  - a rule set loaded from TOML (rates, minimums, policies).
- **Functions:**
  - requirements: uncovered short, long option (including beyond nine months), straddle, covered call and put;
  - hedged-underlying minimums: protective put, conversion, reverse conversion, collar, European long box;
  - stock requirements;
  - spreads: maximum loss by the strike walk, and validity under each `expiry_rule` by the suffix condition.

**Done when** every fixture passes to the cent, including the manual's remaining sample calculations once transcribed.

**Evidence:** `ctest` passes 3 of 3 (commands in CLAUDE.md): `unit` (10 groups, 812,690 checks, including the strike walk against direct evaluation on 2,000 random portfolios and the suffix condition against max-flow on 3,000), `cboe_manual` (8 cases) and `cboe_manual_samples` (53 cases). Every figure matches exactly.

- **Money:** integer millionths of a dollar with 128-bit intermediates, so results are exact and deterministic and the tests compare without tolerance.
- **Rule questions:** Q3 was answered by the manual's numbers. Phase 1 found Q8 to Q12 (rules.md).
- **Review (2026-11-25):** clean out-of-tree build, 3 of 3 suites pass with no warnings. Two samples (short-call-otm, collar) were rechecked by hand against the manual text.
- **Not implemented:** uncovered OTC shorts ((f)(2)(E)(iii)), maintenance on a short index call against a long ETF, `european_calendars = surcharged`, and fractional contracts.

## Phase 2: exact solver

**Status (2026-11-25, done; see Evidence below):**
- **Built:** model builder, checker, dense dual simplex and branch-and-bound (`src/simplex.cpp`, `src/solver.cpp`, `src/checker.cpp`).
- **The crash:** during development, a branch-and-bound bug (branching up on a bound below 1 produced lower > upper, which the simplex accepted as optimal) made every node re-branch the same column. Six orphaned debug runs of it exhausted memory and panicked the Mac. The bug is fixed: `simplex.cpp` rejects lower > upper as infeasible, and branch-and-bound skips empty branches. See CLAUDE.md, "Running code safely".
- **Items closed 2026-11-25:**
  1. **Node limit:** `MipOptions::node_limit` (default 1,000,000; `SolveOptions::node_limit` 200,000, lowered to 20,000 in Phase 6). A hit returns `MipStatus::node_limit` with the best assignment and a proven bound (`Solution::status`, `bound`, `proven_gap`).
  2. **HiGHS export:** `HighsSparseMatrix` already holds the leading 0 of `start_`; the test pushed a second, so HiGHS rejected every model. HiGHS also reports 0, not the offset, for a model with no columns.
  3. **Speed.** Four changes, measured on the HiGHS test:
     - *Share-size congruences.* With 100-, 150- and 10-share series in one balance row, whole-lot balance needs congruences the LP cannot see (net 150-share calls against 100-share calls come in pairs). Branching found that infeasibility only at the bottom of deep subtrees: one 21-series case ran 200,000 nodes without finding any pairing, and setting every deliverable to 100 solved it at the root. Each share size now gets an integer column for its net lots divided by its modulus, branched on first (`aggregates` in `src/solver.cpp`). 30 test cases went from 58 s to 0.02 s. A full lattice basis instead was 2.8 times slower on 1,000 cases.
     - *Search.* A rounding dive with limited backtracking gives a first incumbent at the root and every 64 nodes. The search is best-first with plunging, and nodes store only their bound changes. Pruning uses `SolveOptions::rel_gap` (default 1%, relative to the bound).
     - *Simplex pricing.* Dual steepest edge, exact from the dense inverse, cut the 100-series root LP from 27,476 to 1,750 iterations.
     - *Simplex stalls.* Reduced costs within rounding noise of zero could flip each other's bounds forever, and on degenerate models steps could cycle with no rise in the objective. The flip threshold now widens on repeated optimality checks, and a stall perturbs the costs, then restores them at the perturbed optimum.
  4. **Sanitizers:** an AddressSanitizer and UndefinedBehaviorSanitizer build (commands in CLAUDE.md) passes `unit`, `cboe_manual`, `cboe_manual_samples`, `solver`, `exhaustive` and 100 HiGHS cases, with no reports.
  5. **Trace code:** `BB_TRACE` and `PAIRING_TRACE` removed.
  6. **Long box:** `solver` checks that the model offers a European long box as a template, and that the solve is never worse than the box alone.
- **Found on the way:** the model prices a group at its maximum loss, while Phase 1 prices a spread at the lesser of that and the shorts' uncovered requirement (R2). The two agree wherever pairing pays, so always at the optimum. An assignment accepted within the gap can be priced lower by the checker. The checker's total is reported, and the consistency check now requires only that the model is never below it (and equal when exact).

- **Subproblems:** build them per (account, underlying), with strike-walk loss rows, balance equalities, suffix pairing inequalities, templates and residuals.
- **Algorithms:**
  - a dense bounded-variable dual simplex for the continuous problem;
  - branch-and-bound for grid quantities.
- **Checking:**
  - an independent checker re-derives every structure's validity and requirement with the Phase 1 engine;
  - exhaustive search on small portfolios;
  - differential tests against HiGHS on random portfolios.

**Target decision (2026-11-25, owner):** HiGHS stays the reference. On large portfolios, a requirement slightly above HiGHS's optimum is acceptable in exchange for large speed gains, so branch-and-bound may stop at a relative gap instead of proving optimality. Correctness is tested on many small portfolios and performance on a few large ones. The owner asked the agent to set the values below by judgment; each is marked *(agent's choice)* and is open to revision.

**Done when:**
- **Small, correctness:** the solver matches exhaustive search on at least 1,000 random portfolios of up to 8 positions under every policy. These stay exact: no gap tolerance applies. *(agent's choice)*
- **HiGHS reference:** HiGHS runs with `mip_rel_gap = 0`, so its value is a proven optimum. On at least 1,000 random portfolios of up to 40 series, the solver's requirement is at most 1% above HiGHS's value per case, and never below it by more than 1e-9 relative (a lower value means a bug or an invalid pairing). *(agent's choice: 1% tolerance, 1,000 cases, 40 series)*
- **Large, performance:** five fixed-seed portfolios of 50, 100, 150, 200 and 200 series each finish in at most 30 s under `tools/run_guarded.sh -m 4096`, within the same 1% of HiGHS, with time and gap reported. They run under a budget of 3,000 nodes; a stop at that budget passes if the answer is still within 1%. *(agent's choice: five cases, 30 s each, 3,000 nodes)*
- The checker accepts every solution.

Superseded criterion: match HiGHS to 1e-9 relative on at least 10,000 random portfolios of up to 200 series.

**Evidence (2026-11-25):** `tools/run_guarded.sh -m 4096 -t 1200 -- ctest --test-dir build --output-on-failure` passes 7 of 7 in 510 s. These runs were on Linux (g++ 13.3, HiGHS 1.16.0 built from source); they have not yet been repeated on the Mac with Apple clang.
- `exhaustive`: 3,000 portfolios (1,000 per `expiry_rule`) match brute force exactly, in 4.6 s.
- `highs` (`pairing_highs_tests 1000 40`): 1,000 portfolios, 20,334 series, 100 of them on a 1/10 grid. The LP agrees with HiGHS to 9e-15. The whole-lot result is at most 0.999% above HiGHS's optimum, never below it, and none stopped at the node limit. Ours took 17 s in all (slowest case 7 s); HiGHS took 139 s.
- `highs_large` (`pairing_highs_tests large`):

  | Series | Model (rows x columns) | Ours | Above HiGHS | HiGHS |
  |---|---|---|---|---|
  | 50 | 101 x 218 | 0.17 s, optimal within 1% | 0.33% | 0.03 s |
  | 100 | 294 x 829 | 10.7 s, stopped at 3,000 nodes | 0.91% | 172 s |
  | 150 | 307 x 1,378 | 0.35 s, optimal within 1% | 0.48% | 6.4 s |
  | 200 | 273 x 2,184 | 0.98 s, optimal within 1% | 0.15% | 0.71 s |
  | 200 | 442 x 2,084 | 5.0 s, optimal within 1% | 0.27% | 162 s |

  The 100-series case is the weak one. Its LP bound is 0.41% below the optimum, and the search's best answer within the budget is 0.91% above it, so it passes with little margin. Better incumbents there (stronger dives or local search) are Phase 4 work.

## Phase 3: baselines and benchmarks

- **Greedy baseline:** fixed template priority, nearest strikes first. It stands in for common production practice.
- **Generators:** the portfolio generators in `data/README.md`, with fixed seeds.
- **Measurements:**
  - savings against greedy;
  - the gap between the continuous and whole-contract solves;
  - solve time per subproblem from 10 to 1,000 series;
  - accounts per second in a batch, with and without warm starts;
  - all of the above against HiGHS on the same subproblems.

**Done when** one command regenerates every table from fixed seeds.

**Status (2026-11-25, done):** `tools/run_guarded.sh -m 4096 -t 3000 -- build/pairing_bench > docs/benchmarks.md` regenerates all five tables in about 8 minutes (Linux, g++ 13.3, HiGHS 1.16). `pairing_bench <table>` runs one table: `savings`, `integrality`, `timing`, `batch` or `highs`.
- **Greedy** (`src/greedy.cpp`): verticals and calendars by nearest strike, costliest shorts first, merged into iron condors where Phase 1 prices them lower; then straddles; then covered and protective stock. The `solver` test checks it never beats the exact solve on 600 random books. Two choices made it stronger than a naive version, measured as greedy's mean excess on retail books. The condor merge brought it from 11.1% to 6.9%, and covering the costliest shorts first (instead of index order) brought it to 5.4%.
- **Generators** (`bench/books.hpp`): retail, market maker, adjusted series and adversarial, described in `data/README.md`.
- **Results** (docs/benchmarks.md):
  - The solver saves 57.9% of the standalone requirement on retail books, against 55.4% for greedy. Greedy's excess averages 5.4% (median 0) on retail, 15.5% with adjusted series, 10.8% on market-maker books and 37.5% on the adversarial set.
  - The continuous optimum is already whole for 456 of 496 retail books. With adjusted series, only 232 of 496 are whole, and the mean gap is 3.0% (largest 39%).
  - Market-maker books solve at the root up to 300 series (median 1.8 s). One 1,000-series book took 153 s: its model had 58,601 columns, 57,600 of them short straddle templates, which grow as short puts × short calls, and its root LP took about 107,000 iterations in the dense simplex. The compact straddle form (Phase 4) brought it to 1,765 columns and 18.0 s.
  - Warm-starting each account from the previous account's root basis cuts root iterations 5 to 8 times and raises throughput 1.5 to 2 times (100 series: 23 to 47 accounts per second).
  - On retail books and market-maker books of up to 100 series, the solver is 2.5 to 25 times faster than HiGHS at the median, and on average 0.004% to 0.02% above its optimum.
- **Not covered:** HiGHS is not timed at 300 and 1,000 series or in batches. Real chains (`data/private/`) are not benchmarked.
- **For Phase 4:** the 1,000-series case points at two things: pruning dominated straddle templates (or generating them as needed), and a sparse or structured method in place of the dense inverse.

## Phase 4: structured algorithm and theory

- **Proofs:** write up spec §3.1 items 1, 2, 4 and 5.
- **Algorithm:** dynamic programming over the strike walk for whole contracts; establish its complexity and benchmark it against the Phase 2 solver and HiGHS.
- **Integrality:** when is the continuous solution already whole-contract? Find counterexamples where it is not.
- **Template-only policies:** hardness, or a cited result, for butterfly and condor templates. Check against Matsypura and Timkovsky first.

**Done when** each claim has a proof or a cited result, and the benchmarks say where each algorithm wins.

**Status (2026-11-25, in progress):**
- **Proofs:** written in [proofs.md](proofs.md) for items 1, 2 (with the cut-date argument for the stricter readings), 4 and 5, and short ones for items 3 and 6.
- **Integrality:** the `solver` test keeps two counterexamples: three calls on one deliverable (gap 0.67%) and a one-lot iron condor (0.37%). No 2-series book of 78,000 searched had a gap. No sufficient condition beyond two series yet (proofs.md, "Integrality").
- **Straddles:** done. Above 256 short put-call pairs, the model uses one cheap and one dear column per short and suffix rows instead of one template per pair (proofs.md, "Compact short straddles"). The `solver` test `compact_straddles` checks equal totals against the per-pair form on 400 random books. The 1,000-series book went from 58,601 to 1,765 columns and from 153 s to 18.0 s; 300 series from 1.8 s to 0.73 s median. Below the threshold the per-pair form stays, because the compact form slowed small books (the 1,000 x 40 HiGHS run took 40 s instead of 18 s with it everywhere).
- **Dynamic program:** done for one max-loss group: one expiration, style, listing and deliverable, options only, no straddles (`solve_strike_dp`, `src/dp.cpp`; proofs.md, "Strike dynamic program"). It is exact and pseudo-polynomial, `O(m · N_c N_p · R² · q²)` states with `R` the payoff range over the tick. The `solver` test `strike_dp` matches exact branch-and-bound with straddles off on 1,500 random books. It is slower everywhere measured (benchmarks.md, "Strike dynamic program"): 82 ms median against 0.09 ms at 10 series of up to 50 contracts, and at 100 series it hits its 5,000,000-state limit on every book while branch-and-bound takes 9 to 50 ms. Branch-and-bound stays the solver; the DP is kept as an independent exact check. Multiple expirations, straddles and stock are not in the DP, since each adds a state dimension per expiration or per rank.
- **Hardness (done 2026-11-26):** proved in proofs.md, "Hardness". No cited result was found: Matsypura and Timkovsky (05/2010, Introduction; 04/2010, concluding remarks) state that the complexity with three- and four-leg spreads on individual options is unknown, and give only a heuristic and a polynomial method for portfolios already split into two-leg spreads (sources.md).
  - **Template-only pairing** is NP-hard in the strong sense, by reduction from numerical 3-dimensional matching: with the legacy named spreads when butterflies and condors may have equal intervals of any width (Theorem 1), and with maximum-loss spreads of at most three or at most four legs (Theorem 2).
  - **Adjacent strikes only:** if butterflies and condors count only on consecutive strikes of one evenly spaced grid, a dynamic program runs in time polynomial in the grid length and the contracts held, so that reading is not NP-hard in the strong sense unless P = NP (Proposition 5).
  - **The one-group problem** is NP-hard by reduction from subset sum (Theorem 3), also when every short is priced by R3 from call prices within the no-arbitrage bounds (Theorem 4; the prices are linear, so butterflies are free, a weak arbitrage). With one expiration it is hard only in the weak sense, because the strike dynamic program is pseudo-polynomial. This settles spec §3.4 item 2.
  - **Evidence:** `python3 tools/check_hardness.py` compares each reduction with exhaustive search, with and without the lesser-of clause: 1,000 instances for Theorem 1, 500 for each case of Theorem 2, 1,821 for Theorem 3, 1,500 for Theorem 4 and 600 positions for Proposition 5, all in agreement (about half a minute). The `solver` test `subset_sum_reduction` checks Theorem 4 on 120 instances against exact branch-and-bound and the strike dynamic program (the `solver` suite then has 9 cases and 20,723 checks, 0 failed).
  - **Machine-checked (2026-11-26):** Theorems 1 to 4 in Lean 4.36.0 with Mathlib v4.36.0 (`lean/`, README there). Proved for every instance: each reduction is correct in both directions (`N3DM.theorem1`, `N3DM.theorem2_three`, `N3DM.theorem2_four`, `SubsetSumInstance.theorem3`, `KSubsetSumInstance.theorem4`, and `subsetSum_iff_kSubsetSum` for the step to `k`-subset sum), its output size is bounded (`4n` contracts at strikes at most `2M + 2W` or `(2n + 3)M + W`; `2n + 1` contracts for Theorems 3 and 4), and Theorem 4's prices are within the no-arbitrage bounds and its requirements are R3's. `lake build --wfail` passes with no warnings, `lake env lean AxiomCheck.lean` shows only `propext`, `Classical.choice` and `Quot.sound`, and the Lean CI job (`.github/workflows/lean.yml`) runs both; its first run passed in 3 minutes. Formalizing found no gap in the paper proofs. Not formalized: the source problems' NP-completeness (cited, Garey and Johnson SP13 and SP16; Mathlib has no complexity classes), the polynomial running time of the reductions, membership in NP, and Proposition 5 (a sketched dynamic program; its transitions would need writing out first).
  - **Assumptions:**
    1. "The butterfly case" is read as Matsypura and Timkovsky's question: named spreads of two to four legs on individual options. Butterflies and condors need equal intervals, of any width. No text of NYSE Rule 431(f)(2)(C) is in `refs/`. The reading comes from their use of the rule (05/2010, Sections 2 and 4) and agrees with the NASD's butterfly definition in Notice to Members 01-11, which asks only for equal intervals. That notice was read through a subagent's report (sources.md); put it in `refs/` and read it directly before leaning on it. The narrower reading, adjacent strikes of one grid only, is Proposition 5.
    2. A condor needs all three intervals equal (their Table 2, and the definition deleted from FINRA Rule 4210 as reported in sources.md). If only its wings had to be equal, Theorem 2's condor instance gives the same result.
    3. The objective is the requirement net of long premiums (their "market risk"), because a long is paid in full under every pairing at nine months or less.
    4. Whole contracts, and a positive uncovered requirement for every short.
    5. Theorem 3 takes standalone costs as free inputs, as the general model (spec §2) does. Theorem 4 uses R3 at stock rates with call prices linear in the strike and every strike at least 10% out of the money. Those prices are within the rules and the no-arbitrage bounds, but they are not a realistic chain, and being linear they price butterflies at zero (a weak arbitrage; the earlier wording "free of static arbitrage" was too strong, corrected 2026-11-27).
    6. "Strong" and "weak" are Garey and Johnson's terms. Their book (problems SP13 and SP16) and Lenstra (1983) are cited from memory, not from a copy in `refs/`.
    7. "No cited result" means none in what was checked on 2026-11-26: the three papers in `refs/`; through a subagent's reports, the second ICORES 2012 paper, Coffman, Matsypura and Timkovsky (2009), the abstract and reference list of the 2013 paper and the conference abstract of Chen and Li; and web searches. Rudd and Schroeder (1982) and Chen and Li's paper are unread. Chen and Li's abstract reports an integer margin model equivalent to a linear program. That cannot be the rule of Theorem 1 or 2 unless P = NP, and how it differs is not known (sources.md).
    8. The constants in the constructions are sufficient, not tight (agent's choice): `M = 6nW`, `p = n + 1`, `q = n + 2`, `shift = 8Σ`, `β = 1/(2k)`, `π = 1`.
    9. Check sizes and seeds are the agent's choice: seed 20261126 with up to 5 triples and up to 9 numbers in the script, seed 5,175,000 with 120 instances in the test.
    10. Lean modeling choices (agent's choice): Theorem 4 is stated in units of `1/(2k)` with `K_low = 2S`, one admissible value of the paper's `K_low ≥ 1.1 S`; strikes are integers in ticks; a spread is two multisets of strikes, one entry per contract; R2's maximum loss is taken at the members' strikes; legs are distinct strikes; requirements are abstract, nonnegative, zero exactly for debit spreads (Theorem 1) or exactly when the maximum loss is zero (Theorem 2), with a positive requirement per uncovered short; a matching is a multiset of triples whose projections are `A`, `B` and `C`.
- **Approximation and expirations (2026-11-27, owner asked for both):** proofs.md, Corollary 6 and Proposition 7.
  - *Corollary 6:* unless P = NP, no polynomial algorithm comes within `1 + ρ` of the least total requirement, long premiums included, for any polynomial `ρ`, under the named spreads or a leg limit of three or four, in the strong sense. The old "Not approximable" paragraph said premiums made this vacuous; that holds only when the premiums are large.
  - *Proposition 7:* one group with several expirations is solvable in time polynomial in the contracts held and the strike range when the number of expirations is fixed (the strike walk with a net count per type and expiration), and by `(N + 1)^{2m}` minimum-cost flows when the number of strikes `m` is fixed (the maximum loss depends only on the net contracts at each strike; for fixed totals the rest is a flow).
  - *Evidence:* `python3 tools/check_approx_expiry.py` (15 s): Corollary 6 on 264 matching instances with `ρ = 100` and 60 with `ρ = 10⁶`, both clause settings, and Proposition 7's three methods on 3,000 random books against exhaustive search (219 where the expiration rule changes the minimum), all in agreement. Lean: `N3DM.theorem1_gap`, `theorem2_three_gap`, `theorem2_four_gap` in `lean/PairingHardness/Approx.lean`; `lake build --wfail` passed on the Mac (2026-11-27) and AxiomCheck shows only `propext`, `Classical.choice` and `Quot.sound` for them.
  - *Assumptions (agent's choice):* the underlying at `S = 10u` with `u = M − W + 3` (named) or `1` (leg limit), strikes shifted up by `S`, premiums `π(1 + ((K_top − K)/range)²)` with `π = u/(4nρ)`; check seed 20261127, `ρ` of 100 and 10⁶, books of 2 to 5 strikes, 1 to 4 expirations and up to 3 contracts a series, half of them with shorts leaning to later expirations. The pricing step of Corollary 6 is not in Lean.
  - *Not found:* strong hardness when both the strikes and the expirations grow. A 3-partition reduction with one strike region per bin fails because a bull spread across regions has no loss.
- **Open:** whether the one-group problem with several expirations is NP-hard in the strong sense when the numbers of strikes and of expirations both grow; the same with several deliverables (looks pseudo-polynomial, not checked); whether the adjacent-strike reading is polynomial in the digits of the quantities; leg limits of five or more.

## Phase 5: publish

- **Code:** a public repository with the clean-room note, after checking the employer's outside-activity and IP policy. Done 2026-11-26: https://github.com/brmurrell3/pairing-solver, releases v1.0.0, v1.1.0 (Phase 6 speed, `Book`, hardness results) and v1.2.0 (Phases 7 and 8, determinism, Corollary 6 and Proposition 7; see the end of this file). CI (`.github/workflows/ci.yml`) builds and runs the five non-HiGHS tests and the Python checks on Ubuntu 24.04 (GCC) and macOS (Clang); first run green in under a minute per job. Assumptions: "published version" is a tagged GitHub release with no package registry (owner, 2026-11-26); CI skips the HiGHS tests (about 9 minutes then, about a minute since Phase 7) because HiGHS is not installed there, so they stay a local gate.
- **Write-up:** a project page on brendanmurrell.com covering the formulation, the proofs and the benchmark results.
- **Resume:** a project line on the resume.

## Phase 6: pre-trade check speed

**Why (owner, 2026-11-26):** the solver runs before every order is routed, on automated books of about 1,000 positions, so it must be near realtime. The 18 s for a 1,000-series book is unacceptable. Up to 1% above HiGHS per case is still acceptable in exchange for speed, and HiGHS stays the reference.

**Target** *(agent's choice, open to revision)*: on the owner's Mac (M3 Max), price one order against a solved 1,000-position book in under **50 ms at p99**, and solve a 1,000-position book cold in under **1 s**, with every answer within 1% of HiGHS. The per-order number is the one that matters; the cold solve happens once, when a book is loaded.

**Measured first (2026-11-26, Mac):** the earlier Linux figures did not hold. The generators used the standard library's distributions, which libc++ and libstdc++ implement differently, so the Mac ran a different case set, and on it the 1,000-case HiGHS test failed: ours 175 s against HiGHS's 46 s, 2 node-limit stops, and one large case 70% above HiGHS. The 1,000-series book took 30 s: 6.8 s root LP, then 24 s in 446 dense refactorizations during the rounding dive.

**Done (commits 925313f to dbf13ba):**
- *Simplex:* refactor at an optimality check only after 32 updates or a failed first check; steepest-edge norms kept through the inverse's row updates; refactorization keeps B column-major with a pivot permutation instead of row swaps, logicals first (43 to about 5 ms at 1,182 rows); capacity rows that one column alone uses are dropped (453 of 1,527 rows); the pivot row is formed row-wise from rho's nonzeros; bound changes update the primal values incrementally; dense dot products and row updates use four independent sums so they vectorize.
- *Dive:* the root dive first holds every on-grid integer column and rounds only the fractional ones (about 12 LP solves instead of 300 to 450), then holds only columns at a bound, then (given a guide) holds the columns where the LP agrees with the previous pairing, then holds nothing; the last is skipped when a passed-in incumbent already meets the gap.
- *Model build and checker:* build 85 to 5.8 ms at 1,000 series, mostly by not asking Phase 1 about pairs it always rejects (its rejections are exceptions); the checker's duplicate-leg test 6 to 0.2 ms.
- *Book (`include/pairing/solver.hpp`):* keeps one subproblem solved. A resize updates the bounds that depend on the position's size in place (no model rebuild) and re-solves on the book's own simplex, basis, inverse and pairing. A close holds the position's columns at 0 on the same model and takes its standalone requirement off. Other orders (new series, sign flips, first stock) build a new model started from the book's basis and pairing, matched by row and column keys.
- *Node limit:* `SolveOptions::node_limit` default 200,000 to 20,000. The cases that reach it have weak bounds under `nearest_long` (overlapping groups), not bad answers.
- *Portable generators* (`tests/generate.hpp`): seeded books are now the same on every platform. They exposed a pruning bug in the strike DP (fixed, ab6dea7; proofs.md corrected, 7f981c9).
- *HiGHS test:* a node-limit stop passes if the answer is within the gap of HiGHS (assumption: the Phase 2 criterion is quality, not proof).

**Evidence (2026-11-26, Mac):** `ctest -E highs` passes 5 of 5, also under AddressSanitizer and UndefinedBehaviorSanitizer; the `solver` group `book_orders` checks `what_if` and `fill` against exact cold solves on 300 random books, through every path. `pairing_highs_tests 1000 40`: 0 failures, LP within 1e-15 of HiGHS, at most 0.996% above it, 3 stops at the node limit; ours 4.5 s, HiGHS 28 s. `pairing_highs_tests large`: all five within 0.93%, slowest 0.26 s (HiGHS up to 28 s). docs/benchmarks.md was regenerated in full on the Mac with the portable books, so its tables no longer match the Linux figures quoted under Phase 3.

  | 1,000-series book | Start of Phase 6 (Mac) | Now |
  |---|---|---|
  | Cold solve | 30 s | 0.42 s |
  | Order, resize (200): median / p90 / p99 / max | 3.7 s (cold) | 10.5 / 18 / 23 / 26 ms |
  | Order, new series (20): median / p90 / max | 3.7 s | 19.5 / 20 / 23 ms |
  | Order, close (20): median / p90 / max | 3.7 s | 12 / 20 / 22 ms |

  At 300 series every order prices in under 3.5 ms, at 100 series under 0.6 ms. Order totals differ from a cold solve's by at most 0.033%.

- *Order bounds (owner approved, 2026-11-26):* `Book::bounds(order)` returns a lower bound (the continuous relaxation re-solved from the book's basis) and an upper bound (the book's pairing carried over, priced by the checker: added lots standalone, removed lots trimmed out of their spread with matching units of the other side, other structures broken up). `Book::fits(order, limit)` decides from the bounds and calls `what_if` only when the limit falls between them. On the 1,000-series book bounds take 0.8 ms for a resize or close and 9 ms for a new series; the band (upper − lower) / upper has median 0.009% (resize), 0.014% (new series) and 0.16% (close). The `book_orders` test checks lower ≤ optimum ≤ upper and `fits` on both sides of the exact total for every order.

**Status (2026-11-26): target met.** Every order on the 1,000-series book prices in under 50 ms (worst of 240: 26 ms), and the cold solve takes 0.42 s, with every HiGHS comparison within 1%. Further gains, if wanted:
1. A bound-flipping (long-step) dual ratio test, for the cold solve's root pivots.
2. Hypersparse solves (skipping zeros by a symbolic reach) once etas and pivots dominate.
3. A stronger formulation for `nearest_long`, whose LP bound is 2.5% below the optimum on the two hardest test cases.

## Phase 7: second speed round and determinism (2026-11-27)

**Targets** *(agent's choice, flagged; owner asked for another round)*: on the 1,000-series book, a full order solve (`what_if`) under **10 ms at p99**, `fits` under **0.5 ms**, a cold solve under **0.2 s**; every HiGHS comparison within 1%.

**Profiling.** `sample` against `pairing` runs under the guard (no Xcode on this Mac, so no Instruments). The order path was btran 28%, the reduced-cost recompute at each solve's optimality check 13%, ftran 10%, the model build 10% (new series); the cold solve was half in the per-pivot passes over all n + m variables.

**Done (commits after 1b50720):**
- btran pushes each solved value forward through U by rows and skips zeros; reduced costs are kept between solves, and an optimality check after fewer than 8 pivots does not recompute the primal and dual values (unless a nonbasic variable sits at an artificial bound).
- The ratio test and reduced-cost update run over the pivot row's nonzeros only.
- A bound-flipping (long-step) dual ratio test, after a solve's first 20 pivots: the cold 1,000-series solve went from 6,306 to 790 pivots.
- Model build 5.8 to 3.5 ms: integer payoffs, cached series keys, calls paired only with puts of their expiration and size, straddle partner checks in O(k).
- Tried and reverted: a running-balance form of the straddle matching rows (fewer nonzeros, but 446 more rows; cold solve slower and new-series p99 142 ms), and refactoring every 24 or 40 updates instead of 64 (slower).

**Measured (Mac, before it went onto battery and began throttling background work):**

  | 1,000-series book | Start of Phase 7 | Now |
  |---|---|---|
  | Cold solve | 400 ms | 33 ms |
  | Order, resize: median / p99 / max | 12.4 / 21.9 / 22.5 ms | 2.5 / 3.6 / 5.0 ms |
  | Order, new series: median / p99 / max | 17.7 / 23.4 / 30.2 ms | 7.6 / 10.5 / 10.8 ms |
  | Order, close: median / p99 / max | 10.9 / 24.0 / 25.2 ms | 3.4 / 15.5 / 20.4 ms |
  | `bounds` / `fits` (resize, close): median | 0.70 ms | 0.51 ms |

  The cold-solve and resize targets are met; the new-series p99 (10.5 ms, a model rebuild each), the close tail (1 order in 100 needs 145 warm pivots) and `fits` (0.51 ms) are just over theirs. `pairing_highs_tests 1000 40` and `large`: 0 failures, LP within 6e-16 of HiGHS, every answer within 1%.

**Determinism (owner, 2026-11-27: "do anything we can to preserve determinism").** Measured first on the 1,000-series book: the same input solved twice gave the same answer; but listing the positions in another order moved the total by 0.002%, a warm `what_if` matched a cold solve of the same positions in 0 of 40 orders (totals up to 0.0074% apart, pairings different), and an exact solve (`rel_gap` 0) cannot prove optimality at this size within its node budget (5.5 s, stopped), so exactness is no route to path independence. Done:
- `solve()` and `Book` work in canonical position order (`canonical()`), so the answer depends on the positions, not on how they are listed.
- `Book::fill` re-solves cold, so a book's state, and every later `what_if`, is the same as a new `Book` on the same positions, whatever orders led there. Cost: a fill is a cold solve (about 35 ms at 1,000 series) instead of a warm one; fills are not on the pre-trade path.
- `Book::canonical_what_if(order)` is opt-in full path independence: bit for bit `solve()` of the book after the order, at the cost of a cold solve (about 35 ms median at 1,000 series, against `what_if`'s 2.5 to 8 ms).
- The `determinism` solver test checks all of it on 120 books, pairings included.
- Not deterministic across platforms: the floating-point sums depend on the compiler and CPU, so Linux and the Mac may pick different near-optimal pairings.

**Benchmarks regenerated (2026-11-27):** docs/benchmarks.md, all tables, in about 2 minutes. 1,000-series book: cold 29 ms; per order, p99 7.3 ms (resize), 12.2 ms (new series), 12.0 ms (close), from 200, 20 and 20 orders.

**Scaling to 5,000 series (2026-11-27), the same generator:** model 4,817 x 10,313; cold solve 1.73 s; `what_if` median 223 ms (resize), 291 ms (new series), 227 ms (close, max 1.25 s); `bounds` 8.6 ms, 78 ms for a new series. Ten times the 1,000-series cost per series, because the loss rows make the model dense: each member has a nonzero on every strike where it pays, so the basis holds 937,000 nonzeros at 5,000 series against 63,000 at 1,000 (the LU nucleus stays tiny, 7 columns). ftran over that factor is 52% of an order's time.

**Phase 8: the 5,000-series book (2026-11-27).**
- *Tried and reverted:* each group's loss rows as the strike walk's recursion (P_k = P_{k-1} + ΔK·D_{k-1}, D the running units). The basis's nonzeros barely moved (926,000), the LU nucleus grew from 7 to 607 columns, and the 1,000-series cold solve doubled. Counting the basis's nonzeros by column kind showed why: the members hold 58,000 of them; the compact straddle columns hold 870,000.
- *Done:* above `SolveOptions::straddle_chain_shorts` shorts (2,000, agent's choice) a straddle class's matching rows are a running balance, O(k) nonzeros instead of O(k²); the `compact_straddles` test checks it against both other forms. A 1,000-series book (487 shorts in its class) keeps the direct form; a 5,000-series book (2,531) takes the balance.
- *Result at 5,000 series:* `what_if` median 58 ms (resize, was 223), 93 ms (close, was 227), 195 ms (new series, was 291, but p99 1,080 ms against 402); `bounds` 5 ms; cold solve 1.7 s (unchanged: the balance doubles the pivots, 8,766, while making each cheaper). `pairing_highs_tests 1000 40` and `large`: 0 failures.
- *Lazy straddle rows, measured before building (2026-11-27):* with only the two total rows per class, the 5,000-series root LP takes 581 ms (5,275 pivots) and violates 193 of its 2,531 suffix rows; the full model takes 1,588 ms. Adding violated rows back in rounds would end somewhere between, so at best about a halving of the cold solve, while every Book path (resize, close, new series, bounds) would have to handle a row set that grows with the solves. Not built; the cold solve happens once per book load.
- *New series at 5,000:* also slow when the strike is already held (median 115 ms, p90 977 ms, 30 orders flipping a held series' type), so the cause is the new model's warm start, not a new loss row: the re-solve from the mapped basis takes 700 to 2,500 pivots. Likely cause, unconfirmed: a new short in a class of 2,531 changes which neighbours have cheap and dear columns. At 1,000 series the same orders take 7.5 ms median, 13.5 ms max.
- *New-series warm start, fixed (2026-11-27):* a new short in a class of 2,531 adds a row and a column to the running balance; with the new row's logical basic the chain was cut, the duals above the cut changed, and 1,705 columns came out dual infeasible. `map_basis` now makes a new continuous column in each new equality row its basic variable. New-series p99 1,080 to 162 ms.
- *Strike walk, for very large groups only:* above `SolveOptions::strike_walk_entries` member-strike pairs (2,000,000, agent's choice) a group's loss rows become the strike walk's recursion. A 1,000-series book's group (about 250,000 pairs) keeps the direct rows, where the walk was twice as slow cold.
- *Result at 5,000 series (30 orders of each kind):*

  | 5,000-series book | Start of Phase 8 | Now |
  |---|---|---|
  | Cold solve | 1.73 s | 2.06 s |
  | Resize: median / p99 | 223 / 349 ms | 25 / 203 ms |
  | New series: median / p99 | 291 / 402 ms | 50 / 207 ms |
  | Close: median / p99 | 227 / 1,249 ms | 59 / 348 ms |
  | `bounds` / `fits` (resize, close) | 8.6 ms | 1.6–1.8 ms |

  The 1,000-series numbers are unchanged. HiGHS suites: 0 failures. The cold solve is slower (11,688 pivots against 4,582: both large-book forms add degenerate rows), and each order kind still has a slow tail of a few hundred milliseconds.
- *Tails at 5,000 (2026-11-27):* the slow orders' root re-solve takes 0 to 50 pivots; their time is the held dive's 5 to 8 LP solves, up to 1,000 pivots, rounding 12 to 14 fractional columns one at a time. Rounding them all in one solve when there are 10 or more (and diving on from there when that stays feasible) took the resize p99 from 203 to 89 ms but its median from 25 to 40 ms; the 1,000-series book has fewer to round and is unchanged. New-series and close tails (p99 229 and 312 ms) are orders where that one solve is infeasible and the one-at-a-time dive runs anyway. What would cut them: a valid incumbent for every order, so a dive can stop at a work limit with a good answer.
- *Carried pairing and dive budget (2026-11-27):* a Book now prices the book's pairing carried over the order (the upper bound of `bounds`) before searching, and branch-and-bound takes its value as a cutoff (no model assignment needed: if nothing beats it, it is the answer). Each rounding dive gets `SolveOptions::dive_pivot_limit` pivots (150, agent's choice), enforced inside its LP solves; with a budget the one-shot rounding is off (it won back the resize median) and the later dive stages are skipped once the incumbent meets the gap.

  | 5,000-series book (30 orders each) | Median | p99 |
  |---|---|---|
  | Resize | 25 ms | 74 ms |
  | New series | 53 ms | 76 ms |
  | Close | 54 ms | 99 ms |
  | `bounds` / `fits` | 1.6–1.9 ms | 2.2 ms |

  Against a cold solve of the same positions, `what_if` totals are at most 0.047% above at 5,000 series (mean 0.008% or less) and 0.005% at 1,000. The 1,000-series times are unchanged. The cold solve (2.0 s at 5,000) is untouched.

## Release v1.2.0 (2026-11-27)

A cleanup pass before tagging, at the owner's request ("just looking for the latest to be clean").

- *Benchmarks:* `pairing_bench` now includes a 5,000-series book in "Solve time by size" (one book) and "Pre-trade check" (30 orders of each kind, the first 10 compared against a cold solve, since each takes about 2 s); sizes and counts are the agent's choice. docs/benchmarks.md was regenerated in full, about 3 minutes, with the Mac on battery. 1,000 series: cold 29 ms, order medians 2.6 to 7.3 ms, p99 7.6 to 11.9 ms. 5,000 series: cold 2.0 s, order medians 25 to 53 ms, p99 75 ms (resize, new series) and 103 ms (close; with 30 orders the p99 is the maximum, against 99 ms in Phase 8's run). Orders are at most 0.141% above a cold solve.
- *Evidence:* `ctest` 7 of 7 with HiGHS (`highs` 32 s, `highs_large` 35 s); `pairing_highs_tests 1000 40`: 0 failures, at most 0.991% above HiGHS, ours 4.0 s against HiGHS's 28 s; `large`: 0 failures, at most 0.69% above. `ctest -E highs` under AddressSanitizer and UndefinedBehaviorSanitizer: 5 of 5. A fresh Release build has no compiler warnings (the only linker warning is Homebrew's HiGHS dylib targeting a newer macOS).
- *CI:* also runs `tools/check_hardness.py --quick` (1 s) and `tools/check_approx_expiry.py` in full (15 s).
- *Docs:* README results show 1,000 and 5,000 positions and keep the "not independently reviewed, novelty not established" caveat; proofs.md's opening lists Corollary 6 and Proposition 7. Where spec.md and rules.md paraphrased FINRA's word for the account holder, they now say "account holder" or "ordinary margin accounts" (owner's wording preference); the rule references are unchanged.
- *Not built, found in the pass:* spec §3.4 described the C interface as if it existed; it does not, so the spec now says so. Building it is open.
- *Housekeeping:* the merged `hardness-proofs` branch is deleted; CLAUDE.md says the repository is public; the CMake project version is 1.2.0.

## Phase 9: hypersparse simplex, quotienting, tighter MIP, and Book fast paths (done 2026-11-29)

- **Formulation quotienting (`src/solver.cpp`):**
  - Collapsed contiguous same-type runs in `Builder::straddles()` (running-balance blocks) and `Builder::suffix_rows()`, and emitted expiry suffix rows in `Builder::group()` only for short expirations strictly after the earliest long. At 5,000 series the model drops from `8,639 x 15,618` to `4,831 x 11,810`; at 1,000 series from `1,182 x 4,679` to `886 x 4,679`.
- **Hypersparse dual simplex & zero-allocation `Factor` (`include/pairing/simplex.hpp`, `src/simplex.cpp`):**
  - Stored flat CSC alongside CSR; added persistent `Factor::Workspace` and inverse lookup tables (`inv_row_`, `inv_pos_`); implemented Gilbert–Peierls iterative post-order DFS `ftran_sparse` / `btran_sparse` (falling back to dense loops for `m <= 64` or fill > 10%); replaced dense vector updates and full `std::sort` in BFRT with sparse index updates, `update_sparse`, and min-heap lazy breakpoint extraction.
- **MIP quality & speed (`src/simplex.cpp`):**
  - Enabled budgeted batch rounding in `dive()` (capped at 50 pivots with `Snapshot` rollback on failure) and tracked `free_ints`; added root reduced-cost variable fixing (safe on fractional upper bounds via `ceil`/`floor`); replaced most-fractional branching with Achterberg product pseudocost branching; switched node bound loading to incremental `prev_changed` updates.
- **`Book` pre-trade fast paths (`include/pairing/solver.hpp`, `src/solver.cpp`):**
  - Added `O(1)` incremental `carry_upper()` / `carry()` for non-reducing, same-mark orders (micro-dollar exact via cached `residual_lots_`/`residual_cost_`), an `O(1)` dual-convexity lower bound `fast_lower_bound()` in `Book::fits()`, 2x slack on `payoff`/`slope` bounds in `price_resize()`, and snapshot restoration in `Book::run()` so repeated `what_if` / `fits` checks are strictly idempotent.
- **Tests (`tests/solver.cpp`):** added `hypersparse_factor`, `book_fast_paths`, and `tight_gap_quality`.
- **Evidence (2026-11-29, Mac):**
  - Fresh Release build: 0 compiler warnings on library and test sources.
  - `ctest --test-dir build -E highs`: 5 of 5 (`unit` 0.03 s, `cboe_manual`, `cboe_manual_samples`, `solver` 23.28 s, `exhaustive` 10.04 s).
  - `ctest --test-dir build-asan -E highs` (AddressSanitizer + UndefinedBehaviorSanitizer): 5 of 5 with 0 reports (`solver` 157.75 s, `exhaustive` 24.79 s).
  - `pairing_highs_tests 1000 40`: 10,000 checks, 0 failed, LP within `2.84e-16`, MIP `1.24 s` vs HiGHS `27.96 s`, 0 node-limit stops (was 3).
  - `pairing_highs_tests large`: 55 checks, 0 failed, LP within `2.63e-16`, MIP `0.66 s` total vs HiGHS `183.24 s` (slowest case `#4`: `0.477 s` vs HiGHS `167.94 s`, `0.698%` above).
  - `pairing_highs_tests 200 40 0.002`: 2,000 checks, 0 failed, 0 node-limit stops, `1.34 s` vs HiGHS `4.68 s`.
  - Python checks: `check_fixtures.py` (8/8), `check_structure.py` (0/3000 mismatches), `check_hardness.py --quick` (0.5 s), `check_approx_expiry.py` (all passed).
  - `docs/benchmarks.md` regenerated in full: 5,000-series cold solve `2.03 s` -> `665.18 ms`, `what_if` p99 `56.33 ms` (resize), `73.69 ms` (new series), `68.33 ms` (close, median `32.24 ms`); 1,000-series cold solve `28.96 ms` -> `24.24 ms`, `what_if` p99 `7.25–9.22 ms`.

## Phase 10: an outside plan, checked and built (2026-12-09)

The owner passed on an outside improvement plan ("do you agree? if so implement them all"; 2026-12-09) in five workstreams. Each claim was checked against the repositories before acting; what was built, changed or dropped is below. Agent's choices are marked.

**Claims checked.**
- *True:* Phase 9 was uncommitted in seven files; toml++ was used only by `src/model.cpp`; the HiGHS oracle hard-coded `mip_rel_gap = 0` while the solver ran at 1%, and the HiGHS table stopped at 100 series; the fixtures hold 61 worked examples (8 + 53); the C interface was decided on 2026-11-25 and never built; the proofs.md numbers the plan quotes (5,584.96 / 5,622.60) match.
- *Reproduced:* the 100-series warm batch ran slower than cold (960 against 880 accounts a second, two runs).
- *Not true:* "beats HiGHS by 22 to 277 times". With both stopping at 1% (below), the median speedup is 12 to 30 times up to 1,000 series and 1.7 times at 5,000. The 277 times compared the solver at 1% against HiGHS proving optimality.
- *Mixed machines:* the plan's history of the 1,000-series solve (153 s, 30 s, 420 ms, 29 ms, 24 ms) mixes Linux and Mac runs and model versions, so it is not reused as a measurement.

**Phase 9 landed.** Reviewed (the `fits`/`bounds` shortcuts use the root duals as a dual-feasible point, a valid lower bound by weak duality; the payoff and slope columns' widened bounds are implied bounds), then `ctest` 7 of 7 with HiGHS and the sanitizer build 5 of 5 before committing.

**Warm batch.** A loaded basis started with unit dual steepest-edge weights. Profiling showed the same work per account in both passes, half the pivots warm, each costlier. Exact weights (one btran per row) cut the warm root from 81.5 to 73.4 pivots and make warm faster than cold at every size (100 series: 991 against 980 accounts a second). Only `solve()` computes them: in a `Book` they raised the 1,000-series new-series p99 from 7.3 to 9.6 ms. *Not built:* the plan's reusable batch context; the profile puts the time in pivots, not in building models. The batch test `batch_warm_start` checks warm against cold, exact, on 300 accounts.

**HiGHS at a matched gap.** `oracle::highs` takes `mip_rel_gap` (default 0, so every differential test stays exact). `pairing_bench highs` now has two tables: both at 1% from 10 to 5,000 series, and HiGHS exact against the solver at 1% and 0.1% up to 100 series. *Dropped:* the plan's JSON export; the charts read docs/benchmarks.md, one source for both.

**CI.** `PAIRING_WARNINGS_AS_ERRORS` (off locally, on in CI); a Linux AddressSanitizer and UndefinedBehaviorSanitizer job (`ctest -E highs`, about 6 minutes on the runner); a build without toml++.

**Orders of several legs.** `Book::what_if`, `bounds`, `fits`, `canonical_what_if` and `fill` take an `Order` (option legs netted by series, plus stock). A one-leg order takes the one-leg paths. Otherwise the legs are applied together; if only sizes change the book's simplex re-solves with new bounds (the existing same-shape path, so no new resize path was needed), else a new model starts from the book's basis. Without stock, the book's pairing carried over each leg in turn is the cutoff and upper bound; with stock, the upper bound is every position standalone (*agent's choice*: carrying stock through covered structures was not worth the code). `update_marks` re-marks and re-solves cold, like a fill. *Not built:* the plan's optional spot price on an order; a mark change goes through `update_marks`. Test `book_packages`: 600 random orders of 2 to 4 legs (resizes, closes, flips, new series, new marks, stock) on 120 books, each equal to an exact cold solve, idempotent, inside its bounds, with `fits` exact to the cent; fills and new marks equal a new Book.

**Skewed chain.** `books::skewed`: strikes $1 to $25 apart, 14 expirations to two years (four past nine months), a skewed volatility surface. Two 1,000-series books, American equity with stock and European index, join the pre-trade table. *Not added* to the savings table: its books are 1,000 series, where greedy against exact is the market-maker row's question again.

**No toml++ needed.** Rule-file parsing moved to `src/rules_toml.cpp`; `PAIRING_ENABLE_TOML=OFF` builds the library with no dependency (no `parse_rules`, no tests). *Dropped:* `install()` and a CMake package config; releases are GitHub only, and `add_subdirectory` already works.

**C interface, Python, command line.** `include/pairing/c_api.h` (C11): opaque rules, solution and book handles, flat structs in integer micro-dollars, a status on every call and a per-thread error message; the shared library `pairing_c`. `python/pairing_solver` wraps it with ctypes, standard library only, and is the command line (`python3 -m pairing_solver book.json`). *Changed:* the plan's C++ CLI with its own JSON and TOML parsing became the Python one, so there is one parser. Tests `c_api` (58 checks, compiled as C11) and `python` (the proofs.md iron condor to the cent, a roll through a Book, the command line, the error path) run in CTest. Maintenance cost: about 300 lines of C++ and 400 of Python, both under test.

**Stress test.** `stress` in the `solver` suite: 60 books, 3,600 random steps of what_if, bounds, fill and update_marks with penny and zero marks, $10,000 strikes, 10,000-contract sizes, 10/50/100/150-share deliverables, both styles, LEAPS, OTC longs and closes down to an empty book. *Found a bug:* a warm-started root LP declared infeasible on a badly scaled model (a $10,000 put against 13,000-contract positions); the cold solve of the same positions was fine. A margin model always has a feasible point, so an infeasible root is now retried once from the slack basis, in branch-and-bound and in `bounds()`. *Changed:* a seeded test instead of libFuzzer, so it runs in the sanitizer job.

**Results (2026-12-09, Mac, otherwise idle; docs/benchmarks.md).**

| | 1,000 series | 5,000 series |
|---|---|---|
| Cold solve | 23.5 ms | 646 ms |
| One-leg order: median / p99 | 3.5–5.5 / 7.3–9.0 ms | 26–56 / 57–75 ms |
| Several-leg order: median / p99 | 5.6–7.4 / 10–37 ms | 21–38 / 30–171 ms |
| Skewed chains, every order kind: p99 | 7.7–22.6 ms | |
| Against HiGHS, both at 1% | 21.5x | 1.74x |

The 37 ms is one roll of 20; at 1,000 positions every benchmarked order is under the 50 ms target.

**Evidence.** Release `ctest` 9 of 9 with HiGHS (`highs` 30 s, `highs_large` 180 s, plus `c_api` and `python`); `solver` 16 groups, 89,675 checks, 0 failed. `ctest -E highs` under AddressSanitizer and UndefinedBehaviorSanitizer: 6 of 6 with 0 reports (`solver` 160 s; the Python test is left out of sanitizer builds, since an uninstrumented interpreter cannot load the instrumented library). The four Python checks pass. A fresh build with `PAIRING_WARNINGS_AS_ERRORS=ON` has no warnings.

**Browser playground (milestone 3).** `wasm/build.sh` compiles the library (without toml++ and the C interface) and `wasm/bindings.cpp` with Emscripten into one ES module, 330 KB with the WebAssembly inlined. Embind's `val` reads the book as a plain JS object, so no JSON parser is linked. `node wasm/test.mjs` checks the proofs.md condor (1,629.00, bound 1,622.90) and three calls (5,622.60, bound 50,264.60 / 9) and the error path; a CI job builds and runs it. The build found two files relying on a transitive `<cstdlib>` for `std::llabs`. The site page `static/projects/pairing-solver/playground.html` runs exact (`rel_gap = 0`) with six example books: the condor, the Cboe manual's uneven butterfly, the three calls, adjusted deliverables, a generated 25-series market-maker book, and Theorem 1's worked example. *Agent's choices:* the butterfly's and adjusted book's prices are illustrative (the manual gives none), labeled so on the page; the payoff chart values every option at intrinsic value, said so under it.

**Charts and page (milestone 3).** `tools/site_charts.py` draws the page's three charts (order times at 1,000 and 5,000 series against a 50 ms line, speedup over HiGHS at 1%, savings against greedy) from docs/benchmarks.md, so every number is from the 2026-12-09 run. *Dropped:* the plan's chart of the 1,000-series solve across releases; its history mixes machines, and re-measuring old tags was not worth it. The page states the 5,000-series p99s that miss 50 ms and keeps the hardness caveats (unreviewed, novelty not established).

**Lean (milestone 4, a bounded attempt).** Proved, with only the standard axioms (`AxiomCheck.lean`): `Corollary6Pricing.lean`, the pricing step of Corollary 6 (prices positive, at most the underlying, above intrinsic value, falling, strictly convex on any three strikes; R3 charges every uncovered short at least `u`; the long premiums are at most `u/ρ`); `Formulation.lean`, proofs.md Item 1 (the payoff is least at zero or a strike, calls and puts). *Not attempted:* the rest of the formulation (Items 2 to 6) and the bound on spread requirements in Corollary 6; each needs the solver's model stated in Lean first, which is far beyond a bounded attempt.

**Report (milestone 4).** `docs/report/report.tex` (`latexmk -pdf docs/report/report.tex`), four pages: the problem, the model, the solver, the 2026-12-09 results, the hardness drafts with their caveats (unreviewed, novelty not established), and limitations. The PDF is on the project page, not in the repository.

