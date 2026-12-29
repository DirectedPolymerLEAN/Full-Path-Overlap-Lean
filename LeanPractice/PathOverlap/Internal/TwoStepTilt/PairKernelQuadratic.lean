module

public import LeanPractice.PathOverlap.Internal.TwoStepTilt.PairKernelAlgebra
public import LeanPractice.PathOverlap.Internal.FiniteWalkGreenPotential
import Mathlib.Tactic

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

private theorem scaled_kernel_square {G : Type*} [AddCommGroup G]
    (u : ℝ) (f : FiniteKernel G) :
    (u • f) * kernelReflect (u • f) = u ^ 2 • (f * kernelReflect f) := by
  rw [kernelReflect_smul, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]

theorem twoStepTiltBlockDifference_square_sum {d : ℕ} (hd : 0 < d) :
    simpleWalkKernel hd ^ 2 * twoStepTiltDifferenceKernel d =
      ∑ i : Fin d,
        (((2 * (d : ℝ))⁻¹) • (simpleWalkKernel hd * twoStepTiltAxisDifference i)) *
          kernelReflect (((2 * (d : ℝ))⁻¹) •
            (simpleWalkKernel hd * twoStepTiltAxisDifference i)) := by
  rw [twoStepTiltDifferenceKernel_square_sum, mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [scaled_kernel_square, map_mul, kernelReflect_simpleWalkKernel]
  congr 1
  ring

theorem twoStepTiltGreenDifference_square_sum {d : ℕ} (hd : 0 < d) :
    (simpleWalkKernel hd ^ 2 + simpleWalkKernel hd ^ 4) *
        (simpleWalkKernel hd ^ 2 * twoStepTiltDifferenceKernel d) =
      ∑ i : Fin d,
        ((((2 * (d : ℝ))⁻¹) • (simpleWalkKernel hd ^ 2 * twoStepTiltAxisDifference i)) *
          kernelReflect (((2 * (d : ℝ))⁻¹) •
            (simpleWalkKernel hd ^ 2 * twoStepTiltAxisDifference i)) +
          (((2 * (d : ℝ))⁻¹) • (simpleWalkKernel hd ^ 3 * twoStepTiltAxisDifference i)) *
            kernelReflect (((2 * (d : ℝ))⁻¹) •
              (simpleWalkKernel hd ^ 3 * twoStepTiltAxisDifference i))) := by
  rw [twoStepTiltDifferenceKernel_square_sum, mul_smul_comm, Finset.mul_sum,
    mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [scaled_kernel_square, scaled_kernel_square, map_mul, map_pow,
    kernelReflect_simpleWalkKernel, map_mul, map_pow, kernelReflect_simpleWalkKernel]
  rw [← smul_add]
  congr 1
  ring

theorem twoStepTiltBlockKernel_affine {d : ℕ} (hd : 0 < d) (t : ℝ) :
    simpleWalkKernel hd ^ 4 - twoStepTiltBlockKernel hd t =
      t • (simpleWalkKernel hd ^ 2 * twoStepTiltDifferenceKernel d) := by
  rw [twoStepTiltBlockKernel, twoStepTiltPairKernel_affine, mul_sub, mul_smul_comm]
  have h : simpleWalkKernel hd ^ 2 * simpleWalkKernel hd ^ 2 = simpleWalkKernel hd ^ 4 := by ring
  rw [h]
  abel

end
end LeanPractice.PathOverlap.Internal
