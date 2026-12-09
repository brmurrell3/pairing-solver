module

public import Mathlib

/-!
# Check only the strikes

docs/spec.md §3.1 and docs/proofs.md: a group's payoff at expiration bends only at its
strikes, so its maximum loss is the worst of one linear row per strike. This is what lets
the solver's model write one row per strike instead of a constraint for every price.

For calls and puts with strikes `K i ≥ 0` and signed quantities `q i` (positive long)
whose calls are not net short (`0 ≤ Σ_{calls} q i`, which call balance gives), the payoff
attains its least value over all prices `S ≥ 0` at `0` or at a strike (`strike_check`,
`inf_points_le`). This is proofs.md Item 1 with `0` added to the candidates; under put
balance the payoff is constant on `[0, K_1]`, so `0` adds nothing, which is not formalized
here.
-/

@[expose] public section

namespace PairingHardness

namespace Formulation

variable {ι : Type*} [Fintype ι] (call : ι → Bool) (K q : ι → ℚ)

/-- One contract's payoff at expiration, per unit, at underlying price `S`. -/
def term (c : Bool) (k S : ℚ) : ℚ := if c then max (S - k) 0 else max (k - S) 0

/-- Payoff at expiration of the group, per unit, at underlying price `S`. -/
def payoff (S : ℚ) : ℚ := ∑ i, q i * term (call i) (K i) S

/-- The candidate prices: zero and every strike. -/
def points [DecidableEq ℚ] : Finset ℚ := insert 0 (Finset.univ.image K)

variable {call K q}

/-- Between two neighbouring candidate points the payoff is affine. -/
lemma chord {a b S : ℚ} (hab : a ≤ S) (hSb : S < b)
    (hK : ∀ i, K i ≤ a ∨ b ≤ K i) :
    (b - a) * payoff call K q S = (b - S) * payoff call K q a + (S - a) * payoff call K q b := by
  unfold payoff
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold term
  rcases hK i with h | h <;> cases call i <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- **Check only the strikes.** Every price `S ≥ 0` has a candidate point (zero or a strike)
where the payoff is no higher. -/
theorem strike_check [DecidableEq ℚ] (hq : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => call i), q i) {S : ℚ} (hS : 0 ≤ S) :
    ∃ T ∈ points K, payoff call K q T ≤ payoff call K q S := by
  classical
  set A := (points K).filter (· ≤ S) with hA
  have hA0 : (0 : ℚ) ∈ A := by simp [hA, points, hS]
  set a := A.max' ⟨0, hA0⟩
  have haA : a ∈ A := A.max'_mem _
  have haS : a ≤ S := (Finset.mem_filter.1 haA).2
  have haP : a ∈ points K := (Finset.mem_filter.1 haA).1
  -- Every strike at or below `S` is at or below `a`.
  have hlow : ∀ i, K i ≤ S → K i ≤ a := fun i h =>
    A.le_max' _ (by simp [hA, points, h])
  set B := (Finset.univ.image K).filter (S < ·) with hB
  by_cases hBe : B.Nonempty
  · set b := B.min' hBe
    have hbB : b ∈ B := B.min'_mem _
    have hSb : S < b := (Finset.mem_filter.1 hbB).2
    have hbP : b ∈ points K := Finset.mem_insert_of_mem (Finset.mem_filter.1 hbB).1
    have hK : ∀ i, K i ≤ a ∨ b ≤ K i := fun i => by
      rcases le_or_gt (K i) S with h | h
      · exact Or.inl (hlow i h)
      · exact Or.inr (B.min'_le _ (by simp [hB, h]))
    have hc := chord (call := call) (q := q) haS hSb hK
    have hba : 0 < b - a := by linarith
    rcases le_total (payoff call K q a) (payoff call K q b) with h | h
    · refine ⟨a, haP, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℚ) ≤ S - a)]
    · refine ⟨b, hbP, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℚ) ≤ b - S)]
  · -- Every strike is at or below `S`, so past `a` the payoff rises with slope `Σ q`.
    refine ⟨a, haP, ?_⟩
    have hall : ∀ i, K i ≤ a := fun i => hlow i (by
      by_contra h
      exact hBe ⟨K i, by simp [hB, not_le.mp h]⟩)
    have : payoff call K q S = payoff call K q a +
        (S - a) * ∑ i ∈ Finset.univ.filter (fun i => call i), q i := by
      unfold payoff
      rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold term
      cases call i <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · rw [max_eq_right (by linarith [hall i]), max_eq_right (by linarith [hall i])]
        ring
      · rw [max_eq_left (by linarith [hall i]), max_eq_left (by linarith [hall i])]
        ring
    rw [this]
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ S - a) hq]

/-- Every candidate point is a price, when the strikes are nonnegative. -/
lemma points_nonneg [DecidableEq ℚ] (hK : ∀ i, 0 ≤ K i) : ∀ T ∈ points K, 0 ≤ T := by
  intro T hT
  rcases Finset.mem_insert.1 hT with h | h
  · exact h.ge
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact hK i

/-- So the least payoff over all prices `S ≥ 0` is the least over zero and the strikes:
the maximum loss is the worst of one row per candidate point. -/
theorem inf_points_le [DecidableEq ℚ] (hq : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => call i), q i) {S : ℚ} (hS : 0 ≤ S) :
    (points K).inf' ⟨0, Finset.mem_insert_self _ _⟩ (payoff call K q) ≤ payoff call K q S := by
  obtain ⟨T, hT, h⟩ := strike_check (call := call) (K := K) hq hS
  exact (Finset.inf'_le _ hT).trans h

end Formulation

end PairingHardness
