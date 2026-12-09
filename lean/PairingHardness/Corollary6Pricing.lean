module

public import PairingHardness.Approx
public import PairingHardness.Theorem4

/-!
# Corollary 6: the pricing step

docs/proofs.md, Corollary 6, "Prices": put the underlying at `S = 10u`, shift every strike
up by `S` so every call is out of the money, and price the call at strike `K` at
`C(K) = π (1 + ((K_top − K)/(K_top − K_bottom))²)` with `π = u / (4nρ)`.

Proved here, for `u > 0`, `n ≥ 1`, `ρ ≥ 1` and strikes `S ≤ K_bottom < K_top`:

* `price_pos`, `price_le`, `price_le_und`, `price_gt_intrinsic`: the prices are positive, at
  most `2π`, at most the underlying, and above intrinsic value.
* `price_strictAnti`: they fall in the strike.
* `price_strictConvex`: strictly convex on three strikes, so no vertical or butterfly is free.
* `r3_ge`: R3 at stock rates (`r3Call`) charges every uncovered short at least `S/10 = u`.
* `premiums_le`: `2n` long contracts cost at most `4nπ`, so `ρ L ≤ u`.
* `separates`: with the gap of `Approx.lean` at `μ = u`, the least total is `L` on a
  yes-instance and at least `L + u ≥ (1 + ρ) L` on a no-instance.

Not proved here: that the smallest positive spread requirement on the instance is at least
`u` (the "bound μ" step of the proof, `M − W + 3` for named spreads, `1` under a leg limit).
-/

@[expose] public section

namespace PairingHardness

namespace Corollary6

variable (u n ρ Kb Kt : ℚ)

/-- `π = u / (4nρ)`. -/
def pi : ℚ := u / (4 * n * ρ)

/-- `C(K) = π (1 + ((K_top − K)/(K_top − K_bottom))²)`. -/
def price (K : ℚ) : ℚ := pi u n ρ * (1 + ((Kt - K) / (Kt - Kb)) ^ 2)

variable {u n ρ Kb Kt}

lemma pi_pos (hu : 0 < u) (hn : 1 ≤ n) (hρ : 1 ≤ ρ) : 0 < pi u n ρ := by
  unfold pi; positivity

/-- `2π ≤ u / 2`. -/
lemma two_pi_le (hu : 0 < u) (hn : 1 ≤ n) (hρ : 1 ≤ ρ) : 2 * pi u n ρ ≤ u / 2 := by
  unfold pi
  have : u / (4 * n * ρ) ≤ u / 4 :=
    div_le_div_of_nonneg_left hu.le (by norm_num) (by nlinarith)
  linarith

lemma price_pos (hu : 0 < u) (hn : 1 ≤ n) (hρ : 1 ≤ ρ) (K : ℚ) : 0 < price u n ρ Kb Kt K := by
  unfold price; have := pi_pos hu hn hρ; positivity

/-- At most `2π` between the bottom and top strikes. -/
lemma price_le (hu : 0 < u) (hn : 1 ≤ n) (hρ : 1 ≤ ρ) (hb : Kb < Kt) {K : ℚ} (h1 : Kb ≤ K)
    (h2 : K ≤ Kt) : price u n ρ Kb Kt K ≤ 2 * pi u n ρ := by
  have hD : 0 < Kt - Kb := by linarith
  have hx0 : 0 ≤ (Kt - K) / (Kt - Kb) := div_nonneg (by linarith) hD.le
  have hx1 : (Kt - K) / (Kt - Kb) ≤ 1 := (div_le_one hD).2 (by linarith)
  have : ((Kt - K) / (Kt - Kb)) ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
  unfold price; nlinarith [pi_pos hu hn hρ]

/-- Never above the underlying `S = 10u`. -/
lemma price_le_und (hu : 0 < u) (hn : 1 ≤ n) (hρ : 1 ≤ ρ) (hb : Kb < Kt) {K : ℚ} (h1 : Kb ≤ K)
    (h2 : K ≤ Kt) : price u n ρ Kb Kt K ≤ 10 * u := by
  have := price_le hu hn hρ hb h1 h2; have := two_pi_le hu hn hρ; linarith

/-- Above intrinsic value, which is zero: every strike is at or above the underlying. -/
lemma price_gt_intrinsic (hu : 0 < u) (hn : 1 ≤ n) (hρ : 1 ≤ ρ) {K : ℚ} (hK : 10 * u ≤ K) :
    max (10 * u - K) 0 < price u n ρ Kb Kt K := by
  rw [max_eq_right (by linarith)]; exact price_pos hu hn hρ K

/-- Falling in the strike. -/
lemma price_strictAnti (hu : 0 < u) (hn : 1 ≤ n) (hρ : 1 ≤ ρ) (hb : Kb < Kt) {K K' : ℚ}
    (hK : K < K') (h2 : K' ≤ Kt) : price u n ρ Kb Kt K' < price u n ρ Kb Kt K := by
  have hD : 0 < Kt - Kb := by linarith
  have hπ := pi_pos hu hn hρ
  have h0 : 0 ≤ (Kt - K') / (Kt - Kb) := div_nonneg (by linarith) hD.le
  have hlt : (Kt - K') / (Kt - Kb) < (Kt - K) / (Kt - Kb) := div_lt_div_of_pos_right (by linarith) hD
  have : ((Kt - K') / (Kt - Kb)) ^ 2 < ((Kt - K) / (Kt - Kb)) ^ 2 := by
    exact pow_lt_pow_left₀ hlt h0 (by norm_num)
  unfold price; nlinarith

/-- Strictly convex: for strikes `a < b < c`, the price at `b` lies strictly below the
chord, `(c − a) C(b) < (c − b) C(a) + (b − a) C(c)`. So a call butterfly `a/b/c` costs a
positive debit, and so does every vertical (`price_strictAnti`). -/
lemma price_strictConvex (hu : 0 < u) (hn : 1 ≤ n) (hρ : 1 ≤ ρ) (hb : Kb < Kt) {a b c : ℚ}
    (hab : a < b) (hbc : b < c) :
    (c - a) * price u n ρ Kb Kt b < (c - b) * price u n ρ Kb Kt a + (b - a) * price u n ρ Kb Kt c := by
  have hD : 0 < Kt - Kb := by linarith
  have hπ := pi_pos hu hn hρ
  -- The chord's excess is π (b − a)(c − b)(c − a) / D².
  have key : (c - b) * price u n ρ Kb Kt a + (b - a) * price u n ρ Kb Kt c -
      (c - a) * price u n ρ Kb Kt b = pi u n ρ * ((b - a) * (c - b) * (c - a)) / (Kt - Kb) ^ 2 := by
    unfold price; field_simp; ring
  have : 0 < pi u n ρ * ((b - a) * (c - b) * (c - a)) / (Kt - Kb) ^ 2 := by
    have : 0 < (b - a) * (c - b) * (c - a) := by
      have := sub_pos.2 hab; have := sub_pos.2 hbc; have : 0 < c - a := by linarith
      positivity
    positivity
  linarith

/-- R3 at stock rates charges an uncovered short at least `S/10`, whatever its premium. -/
lemma r3_ge {p : ℚ} (hp : 0 ≤ p) (S K : ℤ) : (S : ℚ) / 10 ≤ r3Call p S K := by
  unfold r3Call; have := le_max_right ((S : ℚ) / 5 - max ((K : ℚ) - S) 0) ((S : ℚ) / 10); linarith

/-- `2n` long contracts, each priced at most `2π`, cost at most `4nπ = u/ρ`. -/
lemma premiums_le (hu : 0 < u) (hn : 1 ≤ n) (hρ : 1 ≤ ρ) {L : ℚ} (hL : L ≤ 2 * n * (2 * pi u n ρ)) :
    ρ * L ≤ u := by
  have h : ρ * (2 * n * (2 * pi u n ρ)) = u := by
    unfold pi; field_simp; ring
  have : ρ * L ≤ ρ * (2 * n * (2 * pi u n ρ)) := mul_le_mul_of_nonneg_left hL (by linarith)
  linarith

/-- The threshold. On a yes-instance the least total is `L`, so an answer less than `1 + ρ`
times the least is below `(1 + ρ) L`. On a no-instance the gap of `Approx.lean` with `μ = u`
puts every total at `L + u` or more, which is at least `(1 + ρ) L`. -/
lemma separates {L : ℚ} (hρL : ρ * L ≤ u) : (1 + ρ) * L ≤ L + u := by linarith

end Corollary6

end PairingHardness
