module

public import LeanPractice.PathOverlap.Internal.TwoStepTilt.PairKernelBounds
import LeanPractice.PathOverlap.WalkPinningDefinitions
import Mathlib.Tactic

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

theorem twoStepTiltDifferenceKernel_reflect (d : ℕ) :
    kernelReflect (twoStepTiltDifferenceKernel d) = twoStepTiltDifferenceKernel d := by
  rw [twoStepTiltDifferenceKernel_square_sum]
  simp only [kernelReflect_smul, map_sum, map_mul, kernelReflect_involutive]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem twoStepTiltPairKernel_reflect {d : ℕ} (hd : 0 < d) (t : ℝ) :
    kernelReflect (twoStepTiltPairKernel hd t) = twoStepTiltPairKernel hd t := by
  rw [twoStepTiltPairKernel_affine]
  simp only [map_sub, map_pow, kernelReflect_simpleWalkKernel,
    kernelReflect_smul, twoStepTiltDifferenceKernel_reflect]

theorem twoStepTiltBlockKernel_reflect {d : ℕ} (hd : 0 < d) (t : ℝ) :
    kernelReflect (twoStepTiltBlockKernel hd t) = twoStepTiltBlockKernel hd t := by
  simp only [twoStepTiltBlockKernel, map_mul, map_pow,
    kernelReflect_simpleWalkKernel, twoStepTiltPairKernel_reflect]

theorem twoStepTiltPairKernel_lower_half {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    ∀ x, ((1 / 2 : ℝ) • (simpleWalkKernel hd ^ 2)).coeff x ≤
      (twoStepTiltPairKernel hd t).coeff x := by
  classical
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hu : (2 * (d : ℝ))⁻¹ ≤ (1 / 2 : ℝ) := by
    apply (inv_le_iff_one_le_mul₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (Nat.cast_pos.2 hd))).2
    linarith only [hd1]
  have ht : t < (1 / 2 : ℝ) := htd.trans_le hu
  have hf (a b : Fin d × Bool) : (1 / 2 : ℝ) ≤ walkPinningTwoStepTiltPairFactor t a b := by
    unfold walkPinningTwoStepTiltPairFactor
    split_ifs <;> linarith only [ht, ht0]
  intro x
  rw [simpleWalkKernel_square_steps]
  unfold twoStepTiltPairKernel
  simp only [Finset.smul_sum, AddMonoidAlgebra.smul_single, smul_eq_mul,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  split_ifs
  · have h := mul_le_mul_of_nonneg_left (hf a b) (sq_nonneg ((2 * (d : ℝ))⁻¹))
    linarith only [h]
  · exact le_rfl

theorem twoStepTiltBlockKernel_holding_lower {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    (simpleWalkKernel hd ^ 4).coeff 0 / 2 ≤ (twoStepTiltBlockKernel hd t).coeff 0 := by
  have h := finiteKernel_mul_mono_left (simpleWalkKernel hd ^ 2)
    ((1 / 2 : ℝ) • (simpleWalkKernel hd ^ 2)) (twoStepTiltPairKernel hd t)
    (finiteKernel_pow_nonneg _ (simpleWalkKernel_nonneg hd) 2)
    (twoStepTiltPairKernel_lower_half hd t ht0 htd) 0
  rw [mul_smul_comm] at h
  have hp : simpleWalkKernel hd ^ 2 * simpleWalkKernel hd ^ 2 = simpleWalkKernel hd ^ 4 := by ring
  rw [hp, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at h
  change _ ≤ (simpleWalkKernel hd ^ 2 * twoStepTiltPairKernel hd t).coeff 0
  linarith only [h]

theorem twoStepTilt_holding_constant_pos {d : ℕ} (hd : 0 < d) :
    0 < (simpleWalkKernel hd ^ 4).coeff 0 / 2 := by
  have h := walkCollisionProbability_pos hd 2
  rw [walkCollisionProbability_eq_return_coeff] at h
  exact div_pos h (by norm_num)

end
end LeanPractice.PathOverlap.Internal
