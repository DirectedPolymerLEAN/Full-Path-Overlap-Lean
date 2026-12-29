module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalConstrainedPartitionFunction
import Drafts.PathOverlap.Frozen.WalkPinningTwoStepTiltChangeOfMeasureBound
import Drafts.PathOverlap.Frozen.WalkPinningTwoStepTiltRenewalComparison
import LeanPractice.PathOverlap.Internal.TimeWindow.Scalars
import LeanPractice.PathOverlap.Internal.TimeWindow.Monotonicity
import LeanPractice.PathOverlap.WalkPinningCoarseGraining

/-! Uniform bounds for the actual modified constrained fractional moments.
The mathematical finite-window argument is from Birkner--Sun (2010), Section4.2.
Here the early uniform bound is obtained from the existing change-of-measure
and renewal-comparison proofs, rather than the printed annealed estimate.
The finite-scale application follows the already certified TimeWindow provider. -/

open scoped BigOperators Classical
open Filter
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem moment_average_nonneg {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    {z : ℝ} (hz : 0 ≤ z) (γ : ℝ) :
    0 ≤ (∑ s : WalkSteps d N,
      Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) γ) /
        (2 * (d : ℝ)) ^ N := by
  exact div_nonneg (Finset.sum_nonneg (fun s _ => Real.rpow_nonneg
    (walkPinningRenewalConstrainedPartitionFunction_nonneg hd hd3 hz s) γ))
      (pow_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d)) N)

theorem moment_average_zero {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) (z γ : ℝ) :
    (∑ s : WalkSteps d 0,
      Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) γ) /
        (2 * (d : ℝ)) ^ 0 = 1 := by
  simp only [walkPinningRenewalConstrainedPartitionFunction_zero, Real.rpow_eq_pow, Real.one_rpow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero,
    nsmul_eq_mul, Nat.cast_one, one_mul, div_one]

theorem uniform_moment_bound {d : ℕ} (hd : 0 < d) (hd4 : 4 ≤ d) :
    ∃ B : ℝ, 0 < B ∧
      ∀ᶠ L : ℕ+ in atTop, ∀ N : ℕ, N ≤ (L : ℕ) →
        (∑ s : WalkSteps d N,
          Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd
            (Nat.le_trans (Nat.le_succ 3) hd4) (1 + (L : ℝ)⁻¹) s) ((9 : ℝ) / 10)) /
              (2 * (d : ℝ)) ^ N ≤ B := by
  obtain ⟨C, hC, δC, hδC, hcost⟩ :=
    walk_pinning_two_step_tilt_change_of_measure_bound hd hd4 ((9 : ℝ) / 10)
      (by norm_num) (by norm_num)
  obtain ⟨K, b, _hb, _hK, c, hc, δR, hδR, hcompare⟩ :=
    walk_pinning_two_step_tilt_renewal_comparison hd hd4
  refine ⟨Real.exp C, Real.exp_pos C, ?_⟩
  have hdimension : 0 < (2 * (d : ℝ))⁻¹ :=
    inv_pos.mpr (mul_pos zero_lt_two (Nat.cast_pos.mpr hd))
  filter_upwards [TimeWindow.sqrt_inv_tendsto.eventually (eventually_lt_nhds hdimension),
    TimeWindow.sqrt_inv_tendsto.eventually (eventually_lt_nhds hδC),
    TimeWindow.sqrt_inv_tendsto.eventually (eventually_lt_nhds hδR)] with L htd htC htR
  intro N hNL
  by_cases hN : N = 0
  · subst N
    rw [moment_average_zero]
    exact Real.one_le_exp_iff.mpr hC.le
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr L.pos
  let t : ℝ := Real.sqrt ((L : ℝ)⁻¹)
  have ht : 0 < t := Real.sqrt_pos.mpr (inv_pos.mpr hL)
  have ht2 : t ^ 2 = (L : ℝ)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hL.le)
  have hz : 1 < 1 + (L : ℝ)⁻¹ := lt_add_of_pos_right 1 (inv_pos.mpr hL)
  have happ := hcost t ht htd htC (1 + (L : ℝ)⁻¹) hz N hNpos
  have hcomp := (hcompare t ht htd htR).2 N hNpos
  rw [ht2] at hcomp
  have hnonneg := TimeWindow.tilted_constrained_nonneg (N := N) hd
    (Nat.le_trans (Nat.le_succ 3) hd4) t ht.le htd (1 + (L : ℝ)⁻¹)
    (zero_le_one.trans hz.le)
  have htiltle : walkPinningTwoStepTiltExpectation hd t ht.le htd
      (fun s : WalkSteps d N => walkPinningRenewalConstrainedPartitionFunction hd
        (Nat.le_trans (Nat.le_succ 3) hd4) (1 + (L : ℝ)⁻¹) s) ≤ 1 :=
    hcomp.trans (RenewalComparison.renewal_count_transform_le_one K (c * t)
      (mul_nonneg hc.le ht.le) N)
  have hpow : Real.rpow (walkPinningTwoStepTiltExpectation hd t ht.le htd
      (fun s : WalkSteps d N => walkPinningRenewalConstrainedPartitionFunction hd
        (Nat.le_trans (Nat.le_succ 3) hd4) (1 + (L : ℝ)⁻¹) s)) ((9 : ℝ) / 10) ≤ 1 := by
    simpa only [Real.rpow_eq_pow, Real.one_rpow] using
      Real.rpow_le_rpow hnonneg htiltle (by norm_num : 0 ≤ (9 : ℝ) / 10)
  exact happ.trans ((mul_le_mul (TimeWindow.uniform_cost C hC.le L N hNL) hpow
    (Real.rpow_nonneg hnonneg ((9 : ℝ) / 10)) (Real.exp_pos C).le).trans_eq
      (mul_one (Real.exp C)))

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
