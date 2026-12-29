module

public import LeanPractice.PathOverlap.Internal.TwoStepTilt.RenewalNormalization
import LeanPractice.PathOverlap.Internal.TwoStepTilt.ReturnKernels
import LeanPractice.PathOverlap.Internal.SimpleWalkHeatKernelUpper
import Drafts.PathOverlap.Frozen.WalkPinningTwoStepTiltGreenFunctionSpec
import Mathlib.Tactic

/-!
Uniform power bounds for the actual two-step tilted renewal gap law. These are
implementation lemmas for the Birkner--Sun (2010), (4.17)/(4.27), comparison.
The fixed positive lower bound for each Green sum comes from duration one;
all dimension-dependent constants precede the tilt and the departure time.
-/

open scoped BigOperators Classical ENNReal
namespace LeanPractice.PathOverlap.Internal
public section

private theorem convolution_pair_power_upper {d : ℕ} (hd : 0 < d)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ, 0 < n → ∀ x : LatticeSite d,
      simpleWalkTransitionProbability hd n x ≤ C * Real.rpow (n : ℝ) (-(d : ℝ) / 2))
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (n l m : ℕ) (hn : 0 < n) (hnl : n ≤ l) :
    (simpleWalkKernel hd ^ l * twoStepTiltPairKernel hd t ^ m).coeff 0 ≤
      C * Real.rpow (n : ℝ) (-(d : ℝ) / 2) := by
  have hl : 0 < l := lt_of_lt_of_le hn hnl
  have hpow : Real.rpow (l : ℝ) (-(d : ℝ) / 2) ≤
      Real.rpow (n : ℝ) (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn) (by exact_mod_cast hnl)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num))
  have hmass : kernelMass (twoStepTiltPairKernel hd t ^ m) = 1 := by
    rw [map_pow, twoStepTiltPairKernel_mass, one_pow]
  have h := finiteKernel_mul_le_mass (simpleWalkKernel hd ^ l)
    (twoStepTiltPairKernel hd t ^ m) (C * Real.rpow (l : ℝ) (-(d : ℝ) / 2))
    (fun x => by rw [← simpleWalkTransitionProbability_eq_coeff]; exact hbound l hl x)
    (finiteKernel_pow_nonneg _ (twoStepTiltPairKernel_nonneg hd t ht0 htd) m) 0
  rw [hmass, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left hpow hC)

theorem twoStepTilt_return_power_upper {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
        (n : ℕ), 0 < n →
        walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd n ≤
            C * Real.rpow (n : ℝ) (-(d : ℝ) / 2) ∧
          walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd n ≤
            C * Real.rpow (n : ℝ) (-(d : ℝ) / 2) := by
  obtain ⟨C, hC, hbound⟩ := simple_walk_transition_probability_upper hd
  refine ⟨C, hC, ?_⟩
  intro t ht0 htd n hn
  have hconv := convolution_pair_power_upper hd C hC.le hbound t ht0 htd
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k, hk⟩ := he
    have hn2 : n = 2 * k := by omega
    rw [hn2] at hn ⊢
    have heven : walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (2 * k) ≤
        C * Real.rpow (2 * k : ℕ) (-(d : ℝ) / 2) := by
      rw [twoStepTiltEvenReturn_even_coeff, twoStepTiltBlockKernel, mul_pow, ← pow_mul]
      exact hconv (2 * k) (2 * k) k hn le_rfl
    cases k with
    | zero => omega
    | succ k =>
      constructor
      · exact heven
      · rw [show 2 * (k + 1) = 2 * k + 2 by omega,
          twoStepTiltOddReturn_even_coeff, twoStepTiltBlockKernel, mul_pow,
          ← pow_mul, ← mul_assoc, ← pow_add]
        exact hconv (2 * k + 2) (4 + 2 * k) k (by omega) (by omega)
  · obtain ⟨k, hk⟩ := ho
    have hn2 : n = 2 * k + 1 := by omega
    rw [hn2] at hn ⊢
    constructor
    · rw [twoStepTiltEvenReturn_odd_coeff, twoStepTiltBlockKernel, mul_pow,
        ← pow_mul, ← mul_assoc, ← pow_add]
      exact hconv (2 * k + 1) (2 + 2 * k) k hn (by omega)
    · rw [twoStepTiltOddReturn_odd_coeff, twoStepTiltBlockKernel, mul_pow,
        ← pow_mul, ← mul_assoc, ← pow_add]
      exact hconv (2 * k + 1) (2 + 2 * k) k hn (by omega)

theorem twoStepTilt_return_one {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd 1 =
        walkCollisionProbability hd 1 ∧
      walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd 1 =
        walkCollisionProbability hd 1 := by
  constructor
  · simpa only [Nat.mul_zero, zero_add, pow_zero, mul_one,
      walkCollisionProbability_eq_return_coeff] using
      twoStepTiltEvenReturn_odd_coeff hd t ht0 htd 0
  · simpa only [Nat.mul_zero, zero_add, pow_zero, mul_one,
      walkCollisionProbability_eq_return_coeff] using
      twoStepTiltOddReturn_odd_coeff hd t ht0 htd 0

theorem twoStepTilt_green_lower {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    walkCollisionProbability hd 1 ≤
        (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd).toReal ∧
      walkCollisionProbability hd 1 ≤
        (walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd).toReal := by
  obtain ⟨_, hfe, _, hfo⟩ :=
    walk_pinning_two_step_tilt_green_functions_pos_finite hd hd3 t ht0 htd
  obtain ⟨he, ho⟩ := twoStepTilt_return_one hd t ht0 htd
  have he' : ENNReal.ofReal (walkCollisionProbability hd 1) ≤
      walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd := by
    rw [← he]
    exact ENNReal.le_tsum (f := fun n : ℕ+ => ENNReal.ofReal
      (walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd n)) 1
  have ho' : ENNReal.ofReal (walkCollisionProbability hd 1) ≤
      walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd := by
    rw [← ho]
    exact ENNReal.le_tsum (f := fun n : ℕ+ => ENNReal.ofReal
      (walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd n)) 1
  constructor
  · simpa only [ENNReal.toReal_ofReal (walkCollisionProbability_pos hd 1).le] using
      ENNReal.toReal_mono hfe he'
  · simpa only [ENNReal.toReal_ofReal (walkCollisionProbability_pos hd 1).le] using
      ENNReal.toReal_mono hfo ho'

theorem twoStepTilt_renewal_kernel_power_upper {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
        (i : ℕ) (r : ℕ+),
        walkPinningTwoStepTiltRenewalKernel hd hd3 t ht0 htd i (i + (r : ℕ))
            (Nat.lt_add_of_pos_right r.pos) ≤
          B * Real.rpow (r : ℝ) (-((d : ℝ) / 2)) := by
  obtain ⟨C, hC, hbound⟩ := twoStepTilt_return_power_upper hd
  let q := walkCollisionProbability hd 1
  have hq : 0 < q := walkCollisionProbability_pos hd 1
  refine ⟨C / q, div_pos hC hq, ?_⟩
  intro t ht0 htd i r
  obtain ⟨he, ho⟩ := twoStepTilt_green_lower hd hd3 t ht0 htd
  obtain ⟨hpe, hpo⟩ := hbound t ht0 htd r r.pos
  have hretE : 0 ≤ walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd r := by
    unfold walkPinningTwoStepTiltEvenStartReturnProbability walkPinningTwoStepTiltExpectation
    apply div_nonneg
    · exact Finset.sum_nonneg (fun s _ => mul_nonneg
        (twoStepTiltDensity_pos hd t ht0 htd s).le
        (simpleWalkTransitionProbability_nonneg hd _ _))
    · positivity
  have hretO : 0 ≤ walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd r := by
    have hn := RenewalPreparation.kernel_nonneg hd hd3 t ht0 htd 1 (1 + (r : ℕ))
      (Nat.lt_add_of_pos_right r.pos)
    simp only [walkPinningTwoStepTiltRenewalKernel, show ¬ Even (1 : ℕ) by decide,
      ite_false, Nat.add_sub_cancel_left] at hn
    have h := (le_div_iff₀ (hq.trans_le ho)).mp hn
    simpa only [zero_mul] using h
  unfold walkPinningTwoStepTiltRenewalKernel
  simp only [Nat.add_sub_cancel_left]
  have hexp : -(d : ℝ) / 2 = -((d : ℝ) / 2) := by ring
  by_cases hi : Even i
  · rw [ite_eq_left hi]
    calc
      _ ≤ walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd r / q :=
        div_le_div_of_nonneg_left hretE hq he
      _ ≤ (C * Real.rpow (r : ℝ) (-(d : ℝ) / 2)) / q :=
        div_le_div_of_nonneg_right hpe hq.le
      _ = _ := by rw [hexp]; ring
  · rw [ite_eq_right hi]
    calc
      _ ≤ walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd r / q :=
        div_le_div_of_nonneg_left hretO hq ho
      _ ≤ (C * Real.rpow (r : ℝ) (-(d : ℝ) / 2)) / q :=
        div_le_div_of_nonneg_right hpo hq.le
      _ = _ := by rw [hexp]; ring

/-- The actual gap masses have a genuine convergent sum, not just a default tsum. -/
theorem twoStepTilt_renewal_kernel_hasSum {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (i : ℕ) :
    HasSum (fun r : ℕ+ => walkPinningTwoStepTiltRenewalKernel hd hd3 t ht0 htd
      i (i + (r : ℕ)) (Nat.lt_add_of_pos_right r.pos)) 1 := by
  have hm := RenewalPreparation.kernel_mass_one hd hd3 t ht0 htd i
  by_cases hs : Summable (fun r : ℕ+ => walkPinningTwoStepTiltRenewalKernel hd hd3 t ht0 htd
      i (i + (r : ℕ)) (Nat.lt_add_of_pos_right r.pos))
  · exact hm ▸ hs.hasSum
  · rw [tsum_eq_zero_of_not_summable hs] at hm
    norm_num at hm

end
end LeanPractice.PathOverlap.Internal
