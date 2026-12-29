module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseSpaceTimeBlock
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarsePairCoefficient
public import LeanPractice.PathOverlap.Internal.LowTemperature.BlockSpatialCount
import Mathlib.Tactic

/-! Finite slices of Lacoin's pair coefficient (4.7), arXiv:0901.0699v3. -/

open scoped Classical

namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

variable {d : ℕ} (n : ℕ+) (hn : 1 < n.val) (C₆ C₇ : ℝ) (h₆ : 0 < C₆) (h₇ : 0 < C₇)

theorem pair_eq_zero_of_time_eq (p q : ℕ+ × LatticeSite d) (he : p.1 = q.1) :
    coarsePairCoefficient n hn C₆ C₇ h₆ h₇ p q = 0 := by
  simp [coarsePairCoefficient, he]

theorem pair_symmetric (p q : ℕ+ × LatticeSite d) :
    coarsePairCoefficient n hn C₆ C₇ h₆ h₇ p q =
      coarsePairCoefficient n hn C₆ C₇ h₆ h₇ q p := by
  simp only [coarsePairCoefficient, Nat.dist_comm p.1.val q.1.val, eq_comm (a := p.1) (b := q.1),
    abs_sub_comm (a := (p.2 _ : ℝ)) (b := (q.2 _ : ℝ))]

theorem pair_nonneg (p q : ℕ+ × LatticeSite d) :
    0 ≤ coarsePairCoefficient n hn C₆ C₇ h₆ h₇ p q := by
  unfold coarsePairCoefficient
  dsimp only
  split_ifs <;> positivity

theorem pair_le_time_envelope (p q : ℕ+ × LatticeSite d) :
    coarsePairCoefficient n hn C₆ C₇ h₆ h₇ p q ≤
      (1 / (100 * C₆ * C₇ * (n.val : ℝ) * Real.sqrt (Real.log (n.val : ℝ)))) *
      (1 / (Nat.dist p.1.val q.1.val : ℝ)) := by
  rw [div_mul_div_comm, one_mul]
  unfold coarsePairCoefficient
  dsimp only
  split_ifs <;> first | exact le_rfl | positivity

/-- Fix the first site and the second time. Both bounds include the equal-time slice. -/
theorem pair_spatial_sums_le (hC : 1 ≤ C₇) (p : ℕ+ × LatticeSite 2)
    (j : ℕ+) (S : Finset (LatticeSite 2)) :
    let V := coarsePairCoefficient (d := 2) n hn C₆ C₇ h₆ h₇
    let D := 100 * C₆ * C₇ * (n.val : ℝ) * Real.sqrt (Real.log (n.val : ℝ))
    (∑ x ∈ S, V p (j, x)) ≤ 9 * C₇ ^ 2 / D ∧
    (∑ x ∈ S, (V p (j, x)) ^ 2) ≤
      9 * C₇ ^ 2 / D ^ 2 * (1 / (Nat.dist p.1.val j.val : ℝ)) := by
  intro V D
  by_cases he : p.1 = j
  · have hz (x : LatticeSite 2) : V p (j, x) = 0 :=
      pair_eq_zero_of_time_eq n hn C₆ C₇ h₆ h₇ _ _ he
    simp only [hz, Finset.sum_const_zero, zero_pow (by decide : 2 ≠ 0)]
    unfold D
    constructor <;> positivity
  let h : ℝ := Nat.dist p.1.val j.val
  have hh : 1 ≤ h := by
    have hne : p.1.val ≠ j.val := fun e => he (Subtype.ext e)
    unfold h
    exact_mod_cast (show 1 ≤ Nat.dist p.1.val j.val from Nat.dist_pos_of_ne hne)
  have hp : 0 < h := lt_of_lt_of_le zero_lt_one hh
  let P := fun x : LatticeSite 2 => ∀ i, |(p.2 i : ℝ) - (x i : ℝ)| ≤ C₇ * Real.sqrt h
  have hr : 1 ≤ C₇ * Real.sqrt h := one_le_mul_of_one_le_of_one_le hC (Real.one_le_sqrt.mpr hh)
  have hc : ((S.filter P).card : ℝ) ≤ 9 * C₇ ^ 2 * h := by
    have a := card_filter_spatial_distance_le S p.2 _ hr
    rw [mul_pow, Real.sq_sqrt hp.le, ← mul_assoc] at a
    exact a
  have hv (x : LatticeSite 2) : V p (j, x) = if P x then 1 / (D * h) else 0 := by
    simp only [V, coarsePairCoefficient, ite_eq_right he, D, h, P]
  have hD : 0 ≤ D := by unfold D; positivity
  constructor
  · simp only [hv]
    rw [← Finset.sum_filter (s := S) (p := P) (f := fun _ => 1 / (D * h)), Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (show 0 ≤ 1 / (D * h) by positivity)).trans_eq ?_
    rw [← mul_div_assoc, mul_one, mul_div_mul_right _ _ hp.ne']
  · simp only [hv, ite_pow, zero_pow (by decide : 2 ≠ 0)]
    rw [← Finset.sum_filter (s := S) (p := P) (f := fun _ => (1 / (D * h)) ^ 2),
      Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (sq_nonneg (1 / (D * h)))).trans_eq ?_
    rw [div_pow, one_pow, mul_pow, ← mul_div_assoc, mul_one, sq h, ← mul_assoc (D ^ 2),
        mul_div_mul_right _ _ hp.ne', div_mul_div_comm, mul_one]

end
end LeanPractice.PathOverlap.Internal.LowTemperature

