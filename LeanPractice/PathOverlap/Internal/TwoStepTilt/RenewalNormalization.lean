module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltRenewalKernel
import Drafts.PathOverlap.Frozen.WalkPinningTwoStepTiltGreenFunctionSpec
import LeanPractice.PathOverlap.WalkPinningTwoStepTiltLaws
import LeanPractice.PathOverlap.WalkPinningRenewal
public import LeanPractice.PathOverlap.WalkPinningCoarseGraining
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

open scoped BigOperators Classical ENNReal
namespace LeanPractice.PathOverlap.RenewalPreparation
open LeanPractice.PathOverlap.Internal
public section

private theorem expectation_nonneg {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (F : WalkSteps d N → ℝ) (hF : ∀ s, 0 ≤ F s) :
    0 ≤ walkPinningTwoStepTiltExpectation hd t ht0 htd F := by
  unfold walkPinningTwoStepTiltExpectation
  apply div_nonneg
  · exact Finset.sum_nonneg (fun s _ =>
      mul_nonneg (twoStepTiltDensity_pos hd t ht0 htd s).le (hF s))
  · positivity

private theorem even_return_nonneg {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (n : ℕ) :
    0 ≤ walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd n := by
  apply expectation_nonneg hd t ht0 htd
  intro s
  exact simpleWalkTransitionProbability_nonneg hd n _

private theorem odd_return_nonneg {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (n : ℕ) :
    0 ≤ walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd n := by
  unfold walkPinningTwoStepTiltOddStartReturnProbability
  apply div_nonneg
  · apply expectation_nonneg hd t ht0 htd
    intro s
    split_ifs
    · exact simpleWalkTransitionProbability_nonneg hd n _
    · exact le_rfl
  · apply expectation_nonneg hd t ht0 htd
    intro s
    positivity

private theorem even_return_sum_eq {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    (∑' n : ℕ+, walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (n : ℕ)) =
      (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd).toReal := by
  unfold walkPinningTwoStepTiltEvenStartGreenFunction
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr (fun n => (ENNReal.toReal_ofReal (even_return_nonneg hd t ht0 htd n)).symm)

private theorem odd_return_sum_eq {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    (∑' n : ℕ+, walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (n : ℕ)) =
      (walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd).toReal := by
  unfold walkPinningTwoStepTiltOddStartGreenFunction
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr (fun n => (ENNReal.toReal_ofReal (odd_return_nonneg hd t ht0 htd n)).symm)

theorem kernel_nonneg {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (i j : ℕ) (hij : i < j) :
    0 ≤ walkPinningTwoStepTiltRenewalKernel hd hd3 t ht0 htd i j hij := by
  unfold walkPinningTwoStepTiltRenewalKernel
  split_ifs
  · exact div_nonneg (even_return_nonneg hd t ht0 htd _) ENNReal.toReal_nonneg
  · exact div_nonneg (odd_return_nonneg hd t ht0 htd _) ENNReal.toReal_nonneg

theorem kernel_mass_one {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (i : ℕ) :
    (∑' n : ℕ+, walkPinningTwoStepTiltRenewalKernel hd hd3 t ht0 htd
      i (i + (n : ℕ)) (by have := n.pos; omega)) = 1 := by
  obtain ⟨he, hfe, ho, hfo⟩ :=
    walk_pinning_two_step_tilt_green_functions_pos_finite hd hd3 t ht0 htd
  have hGe : (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd).toReal ≠ 0 :=
    (ENNReal.toReal_pos he.ne' hfe).ne'
  have hGo : (walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd).toReal ≠ 0 :=
    (ENNReal.toReal_pos ho.ne' hfo).ne'
  by_cases hi : Even i
  · simp only [walkPinningTwoStepTiltRenewalKernel, hi, ite_true, Nat.add_sub_cancel_left]
    rw [tsum_div_const, even_return_sum_eq, div_self hGe]
  · simp only [walkPinningTwoStepTiltRenewalKernel, hi, ite_false, Nat.add_sub_cancel_left]
    rw [tsum_div_const, odd_return_sum_eq, div_self hGo]

theorem kernel_recovers_return {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (i j : ℕ) (hij : i < j) :
    (if Even i then (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd).toReal
      else (walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd).toReal) *
      walkPinningTwoStepTiltRenewalKernel hd hd3 t ht0 htd i j hij =
    (if Even i then walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (j - i)
      else walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (j - i)) := by
  obtain ⟨he, hfe, ho, hfo⟩ :=
    walk_pinning_two_step_tilt_green_functions_pos_finite hd hd3 t ht0 htd
  have hGe : (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd).toReal ≠ 0 :=
    (ENNReal.toReal_pos he.ne' hfe).ne'
  have hGo : (walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd).toReal ≠ 0 :=
    (ENNReal.toReal_pos ho.ne' hfo).ne'
  by_cases hi : Even i
  · simp only [walkPinningTwoStepTiltRenewalKernel, hi, ite_true]
    rw [← mul_div_assoc, mul_comm _ (walkPinningTwoStepTiltEvenStartReturnProbability _ _ _ _ _),
      mul_div_cancel_right₀ _ hGe]
  · simp only [walkPinningTwoStepTiltRenewalKernel, hi, ite_false]
    rw [← mul_div_assoc, mul_comm _ (walkPinningTwoStepTiltOddStartReturnProbability _ _ _ _ _),
      mul_div_cancel_right₀ _ hGo]

theorem normalized_marked_product {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (z : ℝ) (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    (∏ k ∈ A,
      (z / (walkCollisionGreenFunction hd).toReal) *
        (if Even (walkPinningPreviousMarkedTime A k).val then
          (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd).toReal
        else
          (walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd).toReal) *
        walkPinningTwoStepTiltRenewalKernel hd hd3 t ht0 htd
          (walkPinningPreviousMarkedTime A k).val k.val (walkPinningPreviousMarkedTime_lt A k)) =
      ∏ k ∈ A,
        (z / (walkCollisionGreenFunction hd).toReal) *
          (if Even (walkPinningPreviousMarkedTime A k).val then
            walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd
              (k.val - (walkPinningPreviousMarkedTime A k).val)
          else
            walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd
              (k.val - (walkPinningPreviousMarkedTime A k).val)) := by
  apply Finset.prod_congr rfl
  intro k _
  rw [mul_assoc, kernel_recovers_return]

end
end LeanPractice.PathOverlap.RenewalPreparation
