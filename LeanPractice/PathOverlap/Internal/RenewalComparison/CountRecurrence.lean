module

public import LeanPractice.PathOverlap.Internal.RenewalComparison.Count
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Ring

/-! The literal first-gap recurrence, with its positive finite-window sum. -/

open scoped BigOperators Classical ENNReal

namespace LeanPractice.PathOverlap.Internal.RenewalComparison
public section

theorem summable_and_tsum_positive_gap_window (N : ℕ) (f : ℕ+ → ℝ) :
    Summable (fun x : ℕ+ => if (x : ℕ) ≤ N then f x else 0) ∧
      (∑' x : ℕ+, if (x : ℕ) ≤ N then f x else 0) =
        ∑ r : ↥(Finset.Icc (1 : ℕ) N),
          f ⟨r.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp r.property).1⟩ := by
  let g : ↥(Finset.Icc (1 : ℕ) N) → ℕ+ := fun r =>
    ⟨r.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp r.property).1⟩
  let s := Finset.univ.image g
  have hmem (x : ℕ+) : x ∈ s ↔ (x : ℕ) ≤ N := by
    constructor
    · intro hx
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hx
      subst x
      exact (Finset.mem_Icc.mp r.property).2
    · intro hx
      let r : ↥(Finset.Icc (1 : ℕ) N) :=
        ⟨x.val, Finset.mem_Icc.mpr ⟨x.pos, hx⟩⟩
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, Subtype.ext rfl⟩
  have hzero (x : ℕ+) (hx : x ∉ s) : (if (x : ℕ) ≤ N then f x else 0) = 0 :=
    ite_eq_right (fun h => hx ((hmem x).mpr h))
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  change (∑ x ∈ Finset.univ.image g, if (x : ℕ) ≤ N then f x else 0) = _
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro r _
    exact ite_eq_left (Finset.mem_Icc.mp r.property).2
  · intro r _ r' _ heq
    exact Subtype.ext (congrArg PNat.val heq)

theorem renewal_count_transform_first_gap (K : PMF ℕ+) (a : ℝ)
    (N : ℕ) (hN : 0 < N) :
    renewalCountLaplaceTransform K a N =
      (∑' x : ℕ+, if N < (x : ℕ) then (K x).toReal else 0) +
        Real.exp (-a) *
          (∑ r : ↥(Finset.Icc (1 : ℕ) N),
            (K ⟨r.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
              (Finset.mem_Icc.mp r.property).1⟩).toReal *
              renewalCountLaplaceTransform K a (N - r.val)) := by
  have hK : Summable (fun x : ℕ+ => (K x).toReal) :=
    ENNReal.summable_toReal K.tsum_coe_ne_top
  have htail : Summable (fun x : ℕ+ => if N < (x : ℕ) then (K x).toReal else 0) :=
    (hK.indicator {x : ℕ+ | N < (x : ℕ)}).congr
      (fun x => by simp only [Set.indicator_apply, Set.mem_ofPred_eq])
  obtain ⟨hwin, hwin_sum⟩ := summable_and_tsum_positive_gap_window N
    (fun x => (K x).toReal * renewalCountLaplaceTransform K a (N - (x : ℕ)))
  rw [renewal_count_transform_first_gap_series K a N hN]
  calc
    _ = ∑' x : ℕ+, ((if N < (x : ℕ) then (K x).toReal else 0) +
          Real.exp (-a) *
            (if (x : ℕ) ≤ N then
              (K x).toReal * renewalCountLaplaceTransform K a (N - (x : ℕ)) else 0)) := by
      apply tsum_congr
      intro x
      by_cases hx : (x : ℕ) ≤ N
      · simp only [hx, ite_true, not_lt.mpr hx, ite_false, zero_add]
        ring
      · simp only [hx, ite_false, lt_of_not_ge hx, ite_true, mul_one, mul_zero, add_zero]
    _ = (∑' x : ℕ+, if N < (x : ℕ) then (K x).toReal else 0) +
        ∑' x : ℕ+, Real.exp (-a) *
          (if (x : ℕ) ≤ N then
            (K x).toReal * renewalCountLaplaceTransform K a (N - (x : ℕ)) else 0) :=
      htail.tsum_add (hwin.mul_left (Real.exp (-a)))
    _ = (∑' x : ℕ+, if N < (x : ℕ) then (K x).toReal else 0) +
        Real.exp (-a) *
          (∑' x : ℕ+, if (x : ℕ) ≤ N then
            (K x).toReal * renewalCountLaplaceTransform K a (N - (x : ℕ)) else 0) := by
      rw [hwin.tsum_mul_left]
    _ = _ := by
      rw [hwin_sum]
      rfl

end
end LeanPractice.PathOverlap.Internal.RenewalComparison
