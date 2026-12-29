module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltExpectation
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalConstrainedPartitionFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPractice.PathOverlap.Internal.TwoStepTilt.ChangeOfMeasureScalar
import LeanPractice.PathOverlap.WalkPinningCoarseGraining
import Mathlib.Tactic

/-!
The exact approved change-of-measure estimate, from Birkner--Sun (2010),
printed page 430, equation (4.14) and its following density calculation.
The actual density's negative moment is computed over disjoint pairs, bounded
by a quadratic Taylor estimate, and inserted into the existing finite Hölder
inequality. The constants are chosen before the tilt, reward and horizon.
-/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Providers
public section

theorem walk_pinning_two_step_tilt_change_of_measure_bound :
    ∀ {d : ℕ} (hd : 0 < d) (hd4 : 4 ≤ d),
    ∀ (γ : ℝ), 0 < γ → γ < 1 →
    ∃ C : ℝ, 0 < C ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (t : ℝ) (ht : 0 < t) (htd : t < (2 * (d : ℝ))⁻¹),
          t < δ →
            ∀ (z : ℝ), 1 < z → ∀ (N : ℕ), 0 < N →
              (∑ s : WalkSteps d N,
                Real.rpow
                  (walkPinningRenewalConstrainedPartitionFunction hd
                    (Nat.le_trans (Nat.le_succ 3) hd4) z s) γ) /
                  (2 * (d : ℝ)) ^ N ≤
                Real.exp (C * (N : ℝ) * t ^ 2) *
                  Real.rpow
                    (walkPinningTwoStepTiltExpectation hd t ht.le htd
                      (fun s : WalkSteps d N =>
                        walkPinningRenewalConstrainedPartitionFunction hd
                          (Nat.le_trans (Nat.le_succ 3) hd4) z s)) γ := by
  intro d hd hd4 γ hγ hγ1
  obtain ⟨B, hB, hbase⟩ := Internal.twoStepTiltPairPowerMean_le_exp_quadratic hd
    (-γ / (1 - γ))
  have hr : 0 < 1 - γ := sub_pos.mpr hγ1
  refine ⟨B * (1 - γ), mul_pos hB hr, 1 / 2, by norm_num, ?_⟩
  intro t ht htd htδ z hz N _hN
  let F : WalkSteps d N → ℝ := fun s =>
    walkPinningRenewalConstrainedPartitionFunction hd (Nat.le_trans (Nat.le_succ 3) hd4) z s
  have hF (s : WalkSteps d N) : 0 ≤ F s :=
    Internal.walkPinningRenewalConstrainedPartitionFunction_nonneg hd
      (Nat.le_trans (Nat.le_succ 3) hd4) (le_trans zero_le_one hz.le) s
  have hmean : 0 ≤ Internal.twoStepTiltPairPowerMean d (-γ / (1 - γ)) t :=
    Internal.twoStepTiltPairPowerMean_nonneg hd _ t ht.le htd
  have hpow : Internal.twoStepTiltPairPowerMean d (-γ / (1 - γ)) t ^ (N / 2) ≤
      Real.exp (B * t ^ 2) ^ (N / 2) :=
    pow_le_pow_left₀ hmean (hbase t ⟨ht.le, htδ.le⟩) (N / 2)
  have hcost : (Internal.twoStepTiltPairPowerMean d (-γ / (1 - γ)) t ^ (N / 2)) ^
      (1 - γ) ≤ Real.exp (B * (1 - γ) * (N : ℝ) * t ^ 2) := by
    calc
      _ ≤ (Real.exp (B * t ^ 2) ^ (N / 2)) ^ (1 - γ) :=
        Real.rpow_le_rpow (pow_nonneg hmean _) hpow hr.le
      _ = Real.exp (((N / 2 : ℕ) : ℝ) * (B * t ^ 2) * (1 - γ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hMN : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N 2
        calc
          _ = ((N / 2 : ℕ) : ℝ) * (B * (1 - γ) * t ^ 2) := by ring
          _ ≤ (N : ℝ) * (B * (1 - γ) * t ^ 2) :=
            mul_le_mul_of_nonneg_right hMN (by positivity)
          _ = _ := by ring
  have hholder := Internal.average_walk_fractional_moment_le_change_weight hd F
    (fun s => walkPinningTwoStepTiltDensity hd t ht.le htd s) hF
    (fun s => twoStepTiltDensity_pos hd t ht.le htd s) hγ hγ1
  rw [Internal.twoStepTiltDensity_rpow_average hd (-γ / (1 - γ)) t ht.le htd] at hholder
  have hE : 0 ≤ (∑ s : WalkSteps d N,
      walkPinningTwoStepTiltDensity hd t ht.le htd s * F s) / (2 * (d : ℝ)) ^ N :=
    div_nonneg (Finset.sum_nonneg (fun s _ =>
      mul_nonneg (twoStepTiltDensity_pos hd t ht.le htd s).le (hF s)))
      (pow_pos (by positivity : 0 < 2 * (d : ℝ)) N).le
  exact hholder.trans (mul_le_mul_of_nonneg_right hcost (Real.rpow_nonneg hE γ))

end
end LeanPractice.PathOverlap.Providers
