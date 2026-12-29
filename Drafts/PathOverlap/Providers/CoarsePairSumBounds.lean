module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseTimePairSum
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseWalkPairSum

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal

/-- Each row of the inverse-distance sum dominates the first n−1 harmonic terms.
Reflection gives the first i terms. The times after i dominate the remaining terms. -/
private theorem lag_sum_lower (n : ℕ) (hn : 1 < n) :
    (n : ℝ) * Real.log (n : ℝ) ≤
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (Nat.dist i j : ℝ)⁻¹ := by
  have hlog := log_add_one_le_harmonic (n - 1)
  rw [Nat.sub_add_cancel hn.le] at hlog
  calc
    _ = ∑ _ ∈ Finset.range n, Real.log (n : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => hlog.trans ?_
      have hi' := Finset.mem_range.mp hi
      let m := n - (i + 1)
      have hsplit : n - 1 = i + m := by unfold m; omega
      have hrow : n = (i + 1) + m := by unfold m; omega
      rw [hsplit, harmonic, Rat.cast_sum, Finset.sum_range_add]
      conv_rhs => rw [hrow, Finset.sum_range_add, Finset.sum_range_succ]
      rw [Nat.dist_self, Nat.cast_zero, inv_zero, add_zero]
      refine add_le_add ?_ ?_
      · rw [← Finset.sum_range_reflect _ i]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        rw [Rat.cast_inv, Rat.cast_natCast, Nat.dist_eq_sub_of_le_right hj'.le,
          show i - 1 - j + 1 = i - j by omega]
      · refine Finset.sum_le_sum fun j _ => ?_
        rw [Rat.cast_inv, Rat.cast_natCast, Nat.dist_eq_sub_of_le (by omega)]
        exact inv_anti₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))

/-- Both indices advance together, leaving the distance unchanged. The
external sums still run from physical time one through n. -/
private theorem sum_inverse_lags (n : ℕ+) :
    (∑ i : ↥(Finset.Icc (1 : ℕ+) n), ∑ j : ↥(Finset.Icc (1 : ℕ+) n),
      (Nat.dist i.val.val j.val.val : ℝ)⁻¹) =
    ∑ i ∈ Finset.range n.val, ∑ j ∈ Finset.range n.val, (Nat.dist i j : ℝ)⁻¹ := by
  let e : Fin n.val ≃ ↥(Finset.Icc (1 : ℕ+) n) :=
    { toFun := fun i => ⟨Nat.succPNat i.val, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩⟩
      invFun := fun i => ⟨i.val.val - 1, by
        have hu : i.val.val ≤ n.val := (Finset.mem_Icc.mp i.property).2
        exact lt_of_lt_of_le (Nat.sub_lt i.val.property Nat.one_pos) hu⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun i => by
        apply Subtype.ext
        apply Subtype.ext
        exact Nat.sub_add_cancel i.val.property }
  calc
    _ = ∑ i : Fin n.val, ∑ j : Fin n.val, (Nat.dist i.val j.val : ℝ)⁻¹ := by
      symm
      apply Fintype.sum_equiv e
      intro i
      apply Fintype.sum_equiv e
      intro j
      change _ = (Nat.dist i.val.succ j.val.succ : ℝ)⁻¹
      rw [Nat.dist_succ_succ]
    _ = _ := by
      simp_rw [show ∀ i : Fin n.val,
          (∑ j : Fin n.val, (Nat.dist i.val j.val : ℝ)⁻¹) =
            ∑ j ∈ Finset.range n.val, (Nat.dist i.val j : ℝ)⁻¹ from
        fun i => Fin.sum_univ_eq_sum_range (fun j => (Nat.dist i.val j : ℝ)⁻¹) n.val]
      exact Fin.sum_univ_eq_sum_range
        (fun i => ∑ j ∈ Finset.range n.val, (Nat.dist i j : ℝ)⁻¹) n.val

private theorem time_pair_sum_eq (n : ℕ+) (hn : 1 < n.val) :
    coarseTimePairSum n hn =
      (∑ i ∈ Finset.range n.val, ∑ j ∈ Finset.range n.val, (Nat.dist i j : ℝ)⁻¹) /
        ((n.val : ℝ) * Real.sqrt (Real.log (n.val : ℝ))) := by
  rw [← sum_inverse_lags n]
  unfold coarseTimePairSum
  simp_rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp [Nat.dist_self]
  · simp only [ite_eq_right h, one_mul, mul_inv_rev, div_eq_mul_inv]

public section

theorem coarse_pair_sum_bounds : (
∀ (n : ℕ+) (hn : 1 < n.val),
  let D := coarseTimePairSum n hn
  0 < D ∧
    Real.sqrt (Real.log (n.val : ℝ)) ≤ D ∧
    ∀ (d : ℕ) (C₇ : ℝ) (h₇ : 0 ≤ C₇)
        (S : ↥(Finset.Icc (1 : ℕ+) n) → LatticeSite d),
      let X := coarseWalkPairSum n hn C₇ h₇ S
      0 ≤ X ∧ X ≤ D
) := by
  intro n hn D
  have hn' : (1 : ℝ) < n.val := by exact_mod_cast hn
  have hl := Real.log_pos hn'
  have hs := Real.sqrt_pos.2 hl
  have hD : Real.sqrt (Real.log (n.val : ℝ)) ≤ D := by
    dsimp only [D]
    rw [time_pair_sum_eq n hn, le_div_iff₀ (by positivity), mul_left_comm,
      Real.mul_self_sqrt hl.le]
    exact lag_sum_lower n.val hn
  refine ⟨hs.trans_le hD, hD, ?_⟩
  intro d C₇ h₇ S X
  constructor
  · dsimp only [X, coarseWalkPairSum]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs <;> first | exact le_rfl | positivity
  · dsimp only [X, D, coarseWalkPairSum, coarseTimePairSum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs <;> first | exact le_rfl | positivity

end
end LeanPractice.PathOverlap.Internal
