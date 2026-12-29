module

public import LeanPractice.PathOverlap.Internal.TwoStepTilt.ReturnKernels
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltEvenStartGreenFunction
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltOddStartGreenFunction
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Drafts.PathOverlap.Frozen.WalkPinningTwoStepTiltGreenFunctionSpec
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

open scoped BigOperators Classical ENNReal
namespace LeanPractice.PathOverlap.Internal
public section

private theorem tiltExpectation_nonneg {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (F : WalkSteps d N → ℝ) (hF : ∀ s, 0 ≤ F s) :
    0 ≤ walkPinningTwoStepTiltExpectation hd t ht0 htd F := by
  unfold walkPinningTwoStepTiltExpectation
  apply div_nonneg
  · exact Finset.sum_nonneg (fun s _ =>
      mul_nonneg (twoStepTiltDensity_pos hd t ht0 htd s).le (hF s))
  · positivity

private theorem evenReturn_nonneg {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (n : ℕ) :
    0 ≤ walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd n := by
  apply tiltExpectation_nonneg hd t ht0 htd
  intro s
  exact simpleWalkTransitionProbability_nonneg hd n _

private theorem oddReturn_nonneg {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (n : ℕ) :
    0 ≤ walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd n := by
  unfold walkPinningTwoStepTiltOddStartReturnProbability
  apply div_nonneg
  · apply tiltExpectation_nonneg hd t ht0 htd
    intro s
    split_ifs
    · exact simpleWalkTransitionProbability_nonneg hd n _
    · exact le_rfl
  · apply tiltExpectation_nonneg hd t ht0 htd
    intro s
    positivity

private theorem evenReturn_hasSum {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    HasSum (fun n : ℕ+ => walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd n)
      (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd).toReal := by
  obtain ⟨_he, hfe, _ho, _hfo⟩ :=
    walk_pinning_two_step_tilt_green_functions_pos_finite hd hd3 t ht0 htd
  have hs := ENNReal.summable_toReal hfe
  have heq :
      (fun n : ℕ+ => (ENNReal.ofReal
        (walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd n)).toReal) =
      (fun n : ℕ+ => walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd n) :=
    funext (fun n => ENNReal.toReal_ofReal (evenReturn_nonneg hd t ht0 htd n))
  change Summable (fun n : ℕ+ => (ENNReal.ofReal
    (walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd n)).toReal) at hs
  rw [heq] at hs
  have hsum : (∑' n : ℕ+, walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd n) =
      (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd).toReal := by
    unfold walkPinningTwoStepTiltEvenStartGreenFunction
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    exact tsum_congr (fun n => (ENNReal.toReal_ofReal (evenReturn_nonneg hd t ht0 htd n)).symm)
  rw [← hsum]
  exact hs.hasSum

private theorem oddReturn_hasSum {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    HasSum (fun n : ℕ+ => walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd n)
      (walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd).toReal := by
  obtain ⟨_he, _hfe, _ho, hfo⟩ :=
    walk_pinning_two_step_tilt_green_functions_pos_finite hd hd3 t ht0 htd
  have hs := ENNReal.summable_toReal hfo
  have heq :
      (fun n : ℕ+ => (ENNReal.ofReal
        (walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd n)).toReal) =
      (fun n : ℕ+ => walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd n) :=
    funext (fun n => ENNReal.toReal_ofReal (oddReturn_nonneg hd t ht0 htd n))
  change Summable (fun n : ℕ+ => (ENNReal.ofReal
    (walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd n)).toReal) at hs
  rw [heq] at hs
  have hsum : (∑' n : ℕ+, walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd n) =
      (walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd).toReal := by
    unfold walkPinningTwoStepTiltOddStartGreenFunction
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    exact tsum_congr (fun n => (ENNReal.toReal_ofReal (oddReturn_nonneg hd t ht0 htd n)).symm)
  rw [← hsum]
  exact hs.hasSum

private theorem hasSum_group_pairs {f : ℕ → ℝ} {a : ℝ} (hf : HasSum f a) :
    HasSum (fun m : ℕ => f (2 * m) + f (2 * m + 1)) a := by
  have he : Summable (fun m : ℕ => f (2 * m)) :=
    hf.summable.comp_injective (fun m n h => by omega)
  have ho : Summable (fun m : ℕ => f (2 * m + 1)) :=
    hf.summable.comp_injective (fun m n h => by omega)
  have hsum : (∑' m : ℕ, f (2 * m)) + (∑' m : ℕ, f (2 * m + 1)) = a :=
    (tsum_even_add_odd he ho).trans hf.tsum_eq
  rw [← hsum]
  exact he.hasSum.add ho.hasSum

/-- Positive odd-start durations are grouped as2m+1 and2m+2. -/
theorem twoStepTilt_oddGreen_hasSum {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    HasSum (fun m : ℕ =>
      ((simpleWalkKernel hd ^ 2 + simpleWalkKernel hd ^ 4) *
        twoStepTiltBlockKernel hd t ^ m).coeff 0)
      (walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd).toReal := by
  have hs : HasSum (fun n : ℕ =>
      walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (n + 1))
      (walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd).toReal :=
    hasSum_pnat_iff_hasSum_succ.mp (oddReturn_hasSum hd hd3 t ht0 htd)
  have hp (m : ℕ) :
      ((simpleWalkKernel hd ^ 2 + simpleWalkKernel hd ^ 4) *
        twoStepTiltBlockKernel hd t ^ m).coeff 0 =
      walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (2 * m + 1) +
        walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (2 * m + 2) := by
    rw [twoStepTiltOddReturn_odd_coeff, twoStepTiltOddReturn_even_coeff]
    simp only [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (hasSum_group_pairs hs).congr_fun hp

theorem twoStepTilt_oddGreen_summable {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    Summable (fun m : ℕ =>
      ((simpleWalkKernel hd ^ 2 + simpleWalkKernel hd ^ 4) *
        twoStepTiltBlockKernel hd t ^ m).coeff 0) :=
  (twoStepTilt_oddGreen_hasSum hd hd3 t ht0 htd).summable

theorem twoStepTilt_oddGreen_tsum {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    (walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd).toReal =
      ∑' m : ℕ, ((simpleWalkKernel hd ^ 2 + simpleWalkKernel hd ^ 4) *
        twoStepTiltBlockKernel hd t ^ m).coeff 0 :=
  (twoStepTilt_oddGreen_hasSum hd hd3 t ht0 htd).tsum_eq.symm

/-- The even-start series contains its duration-zero term once; that term is1. -/
theorem twoStepTilt_evenGreen_hasSum {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    HasSum (fun m : ℕ =>
      (((1 : FiniteKernel (LatticeSite d)) + simpleWalkKernel hd ^ 2) *
        twoStepTiltBlockKernel hd t ^ m).coeff 0)
      ((walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd).toReal + 1) := by
  have hzero : walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd 0 = 1 := by
    have hz := twoStepTiltEvenReturn_even_coeff hd t ht0 htd 0
    simpa only [Nat.mul_zero, pow_zero, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_true] using hz
  have hs : HasSum (fun n : ℕ =>
      walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd n)
      ((walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd).toReal + 1) := by
    have h := hasSum_pnat_iff.mp (evenReturn_hasSum hd hd3 t ht0 htd)
    simpa only [hzero] using h
  have hp (m : ℕ) :
      (((1 : FiniteKernel (LatticeSite d)) + simpleWalkKernel hd ^ 2) *
        twoStepTiltBlockKernel hd t ^ m).coeff 0 =
      walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (2 * m) +
        walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (2 * m + 1) := by
    rw [twoStepTiltEvenReturn_even_coeff, twoStepTiltEvenReturn_odd_coeff]
    simp only [add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (hasSum_group_pairs hs).congr_fun hp

theorem twoStepTilt_evenGreen_summable {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    Summable (fun m : ℕ =>
      (((1 : FiniteKernel (LatticeSite d)) + simpleWalkKernel hd ^ 2) *
        twoStepTiltBlockKernel hd t ^ m).coeff 0) :=
  (twoStepTilt_evenGreen_hasSum hd hd3 t ht0 htd).summable

theorem twoStepTilt_evenGreen_tsum_add_one {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    (∑' m : ℕ, (((1 : FiniteKernel (LatticeSite d)) + simpleWalkKernel hd ^ 2) *
      twoStepTiltBlockKernel hd t ^ m).coeff 0) =
    (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd).toReal + 1 :=
  (twoStepTilt_evenGreen_hasSum hd hd3 t ht0 htd).tsum_eq

theorem twoStepTilt_evenGreen_tsum {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd).toReal =
      (∑' m : ℕ, (((1 : FiniteKernel (LatticeSite d)) + simpleWalkKernel hd ^ 2) *
        twoStepTiltBlockKernel hd t ^ m).coeff 0) - 1 := by
  rw [twoStepTilt_evenGreen_tsum_add_one hd hd3 t ht0 htd]
  ring

private theorem original_collision_pair {d : ℕ} (hd : 0 < d) (m : ℕ) :
    ((simpleWalkKernel hd ^ 2 + simpleWalkKernel hd ^ 4) *
      (simpleWalkKernel hd ^ 4) ^ m).coeff 0 =
    walkCollisionProbability hd (2 * m + 1) + walkCollisionProbability hd (2 * m + 2) := by
  simp only [walkCollisionProbability_eq_return_coeff, add_mul, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, ← pow_mul, ← pow_add]
  rw [show 2 + 4 * m = 2 * (2 * m + 1) by omega,
    show 4 + 4 * m = 2 * (2 * m + 2) by omega]

/-- The original positive-time collision Green sum has no zero-duration term. -/
theorem originalCollisionGreen_block_hasSum {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) :
    HasSum (fun m : ℕ =>
      ((simpleWalkKernel hd ^ 2 + simpleWalkKernel hd ^ 4) *
        (simpleWalkKernel hd ^ 4) ^ m).coeff 0) (walkCollisionGreenFunction hd).toReal := by
  have hs : HasSum (fun n : ℕ => walkCollisionProbability hd (n + 1))
      (walkCollisionGreenFunction hd).toReal :=
    hasSum_pnat_iff_hasSum_succ.mp (hasSum_walkCollisionProbability hd hd3)
  exact (hasSum_group_pairs hs).congr_fun (original_collision_pair hd)

theorem originalCollisionGreen_block_summable {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) :
    Summable (fun m : ℕ =>
      ((simpleWalkKernel hd ^ 2 + simpleWalkKernel hd ^ 4) *
        (simpleWalkKernel hd ^ 4) ^ m).coeff 0) :=
  (originalCollisionGreen_block_hasSum hd hd3).summable

theorem originalCollisionGreen_block_tsum {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) :
    (walkCollisionGreenFunction hd).toReal =
      ∑' m : ℕ, ((simpleWalkKernel hd ^ 2 + simpleWalkKernel hd ^ 4) *
        (simpleWalkKernel hd ^ 4) ^ m).coeff 0 :=
  (originalCollisionGreen_block_hasSum hd hd3).tsum_eq.symm

theorem twoStepTilt_oddGreen_term_nonneg {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (m : ℕ) :
    0 ≤ ((simpleWalkKernel hd ^ 2 + simpleWalkKernel hd ^ 4) *
      twoStepTiltBlockKernel hd t ^ m).coeff 0 := by
  exact finiteKernel_mul_nonneg _ _
    (finiteKernel_add_nonneg _ _
      (finiteKernel_pow_nonneg _ (simpleWalkKernel_nonneg hd) 2)
      (finiteKernel_pow_nonneg _ (simpleWalkKernel_nonneg hd) 4))
    (finiteKernel_pow_nonneg _ (twoStepTiltBlockKernel_nonneg hd t ht0 htd) m) 0

theorem twoStepTilt_evenGreen_term_nonneg {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (m : ℕ) :
    0 ≤ (((1 : FiniteKernel (LatticeSite d)) + simpleWalkKernel hd ^ 2) *
      twoStepTiltBlockKernel hd t ^ m).coeff 0 := by
  exact finiteKernel_mul_nonneg _ _
    (finiteKernel_add_nonneg _ _ finiteKernel_one_nonneg
      (finiteKernel_pow_nonneg _ (simpleWalkKernel_nonneg hd) 2))
    (finiteKernel_pow_nonneg _ (twoStepTiltBlockKernel_nonneg hd t ht0 htd) m) 0

theorem originalCollisionGreen_block_term_nonneg {d : ℕ} (hd : 0 < d) (m : ℕ) :
    0 ≤ ((simpleWalkKernel hd ^ 2 + simpleWalkKernel hd ^ 4) *
      (simpleWalkKernel hd ^ 4) ^ m).coeff 0 := by
  exact finiteKernel_mul_nonneg _ _
    (finiteKernel_add_nonneg _ _
      (finiteKernel_pow_nonneg _ (simpleWalkKernel_nonneg hd) 2)
      (finiteKernel_pow_nonneg _ (simpleWalkKernel_nonneg hd) 4))
    (finiteKernel_pow_nonneg _ (finiteKernel_pow_nonneg _ (simpleWalkKernel_nonneg hd) 4) m) 0

end
end LeanPractice.PathOverlap.Internal
