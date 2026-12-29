module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltRenewalKernel
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionGreenFunction
import Drafts.PathOverlap.Frozen.WalkPinningTwoStepTiltGreenFunctionDecrease
import Drafts.PathOverlap.Frozen.WalkPinningTwoStepTiltGreenFunctionSpec
import LeanPractice.PathOverlap.WalkPinningRenewal
import Mathlib.Tactic

/-!
Each contact has a uniform exponential loss at reward 1+t^2. This consumes the
certified linear Green decrease, as in Birkner--Sun (2010), (4.17)/(4.27).
The constants depend only on the fixed dimension and precede the tilt.
-/

open scoped BigOperators Classical ENNReal
namespace LeanPractice.PathOverlap.Internal
public section

theorem twoStepTilt_contact_factor_le {d : ℕ} (hd : 0 < d) (hd4 : 4 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (t : ℝ) (ht : 0 < t) (htd : t < (2 * (d : ℝ))⁻¹),
        t < δ → ∀ i : ℕ,
          0 ≤ ((1 + t ^ 2) / (walkCollisionGreenFunction hd).toReal) *
            (if Even i then (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht.le htd).toReal
            else (walkPinningTwoStepTiltOddStartGreenFunction hd t ht.le htd).toReal) ∧
          ((1 + t ^ 2) / (walkCollisionGreenFunction hd).toReal) *
            (if Even i then (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht.le htd).toReal
            else (walkPinningTwoStepTiltOddStartGreenFunction hd t ht.le htd).toReal) ≤
              Real.exp (-c * t) := by
  obtain ⟨c0, hc0, δ0, hδ0, hdec⟩ :=
    walk_pinning_two_step_tilt_green_functions_decrease hd hd4
  refine ⟨c0 / 2, by positivity, min δ0 (c0 / 2), lt_min hδ0 (by positivity), ?_⟩
  intro t ht htd htδ i
  obtain ⟨he, ho⟩ := hdec t ht htd (htδ.trans_le (min_le_left _ _))
  have htSmall : t < c0 / 2 := htδ.trans_le (min_le_right _ _)
  have hd3 : 3 ≤ d := by omega
  have hG : 0 < (walkCollisionGreenFunction hd).toReal :=
    walkCollisionGreenFunction_toReal_pos hd hd3
  have hz : 0 < (1 + t ^ 2) / (walkCollisionGreenFunction hd).toReal :=
    div_pos (by positivity) hG
  have hpar :
      (if Even i then (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht.le htd).toReal
       else (walkPinningTwoStepTiltOddStartGreenFunction hd t ht.le htd).toReal) ≤
        (1 - c0 * t) * (walkCollisionGreenFunction hd).toReal := by
    split_ifs
    · exact he.le.trans ho
    · exact ho
  constructor
  · apply mul_nonneg hz.le
    split_ifs <;> exact ENNReal.toReal_nonneg
  · calc
      _ ≤ ((1 + t ^ 2) / (walkCollisionGreenFunction hd).toReal) *
          ((1 - c0 * t) * (walkCollisionGreenFunction hd).toReal) :=
        mul_le_mul_of_nonneg_left hpar hz.le
      _ = (1 + t ^ 2) * (1 - c0 * t) := by field_simp
      _ ≤ 1 - (c0 / 2) * t := by
        have h2 : t ^ 2 ≤ (c0 / 2) * t := by
          have h := mul_nonneg ht.le (sub_nonneg.mpr htSmall.le)
          nlinarith only [h]
        have h3 : 0 ≤ c0 * t ^ 3 := mul_nonneg hc0.le (pow_nonneg ht.le 3)
        nlinarith only [h2, h3]
      _ ≤ Real.exp (-(c0 / 2) * t) := by
        simpa only [sub_eq_add_neg, neg_mul, add_comm] using
          Real.add_one_le_exp (-(c0 / 2) * t)

end
end LeanPractice.PathOverlap.Internal
