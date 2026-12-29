module

public import LeanPractice.PathOverlap.Internal.TimeWindow.Bound
public import LeanPractice.PathOverlap.Internal.TimeWindow.Limit
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalConstrainedPartitionFunction
import Drafts.PathOverlap.Frozen.WalkPinningTwoStepTiltChangeOfMeasureBound
import Drafts.PathOverlap.Frozen.WalkPinningTwoStepTiltRenewalComparison

/-! The exact approved integer time-window theorem, from the fixed-law comparison
and the proved renewal-count decay estimate. All witnesses precede the scale and
horizon. The lower endpoint is a ceiling, with no shift in physical time. -/

open scoped BigOperators Classical
open Filter
namespace LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal.TimeWindow
public section

theorem walk_pinning_renewal_constrained_fractional_moments_time_window_decay :
    ∀ {d : ℕ} (hd : 0 < d) (hd4 : 4 ≤ d),
      ∀ (ε γ : ℝ),
        0 < ε → ε < 1 / 2 →
        0 < γ → γ < 1 →
        1 - ε < 2 * γ - 1 →
        2 - 2 * γ < γ * (1 / 2 - ε) →
        ∀ η : ℝ, 0 < η →
          ∀ᶠ L : ℕ+ in atTop,
            ∀ N : ℕ,
              Real.rpow (L : ℝ) (1 - ε) ≤ (N : ℝ) →
              N ≤ (L : ℕ) →
              Real.rpow (L : ℝ) (2 - 2 * γ) *
                ((∑ s : WalkSteps d N,
                    Real.rpow
                      (walkPinningRenewalConstrainedPartitionFunction hd
                        (Nat.le_trans (Nat.le_succ 3) hd4)
                        (1 + (L : ℝ)⁻¹) s) γ) /
                  (2 * (d : ℝ)) ^ N) < η :=
by
  intro d hd hd4 ε γ hε hεh hγ hγ1 _hearly hexp
  obtain ⟨ha, _ha1, hs, hδ1, _hr, hδ12, hδ2⟩ :=
    window_exponents ε γ hε hεh hγ hγ1 hexp
  obtain ⟨C, hC, δC, hδC, hcost⟩ :=
    walk_pinning_two_step_tilt_change_of_measure_bound hd hd4 γ hγ hγ1
  obtain ⟨K, b, hb, hK, c, hc, δR, hδR, hcompare⟩ :=
    walk_pinning_two_step_tilt_renewal_comparison hd hd4
  have hp : 2 ≤ (d : ℝ) / 2 := by
    have hdreal : (4 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd4
    linarith only [hdreal]
  have hrγ : ((2 - 2 * γ) / (γ * (1 - ε))) * γ = (2 - 2 * γ) / (1 - ε) := by
    field_simp
  have hlimit := count_majorant_tendsto K ((d : ℝ) / 2) b C (1 - ε) γ
    ((2 - 2 * γ) / (γ * (1 - ε))) c hp hb hK ha hγ hc hδ1 hδ12 hδ2
  have hdimension : 0 < (2 * (d : ℝ))⁻¹ :=
    inv_pos.mpr (mul_pos zero_lt_two (Nat.cast_pos.mpr hd))
  intro η hη
  filter_upwards [hlimit.eventually (eventually_lt_nhds hη),
    sqrt_inv_tendsto.eventually (eventually_lt_nhds hdimension),
    sqrt_inv_tendsto.eventually (eventually_lt_nhds hδC),
    sqrt_inv_tendsto.eventually (eventually_lt_nhds hδR)] with L hηL htd htC htR
  intro N hNlower hNupper
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr L.pos
  have hN : 0 < N := by
    exact_mod_cast (Real.rpow_pos_of_pos hL (1 - ε)).trans_le hNlower
  let t : ℝ := Real.sqrt ((L : ℝ)⁻¹)
  have ht : 0 < t := Real.sqrt_pos.mpr (inv_pos.mpr hL)
  have ht2 : t ^ 2 = (L : ℝ)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hL.le)
  have hz : 1 < 1 + (L : ℝ)⁻¹ := lt_add_of_pos_right 1 (inv_pos.mpr hL)
  have happ := hcost t ht htd htC (1 + (L : ℝ)⁻¹) hz N hN
  have hcomp := (hcompare t ht htd htR).2 N hN
  rw [ht2] at hcomp
  have hnonneg := tilted_constrained_nonneg (N := N) hd
    (Nat.le_trans (Nat.le_succ 3) hd4) t ht.le htd (1 + (L : ℝ)⁻¹)
    (zero_le_one.trans hz.le)
  have hmoment :
      (∑ s : WalkSteps d N, Real.rpow
        (walkPinningRenewalConstrainedPartitionFunction hd
          (Nat.le_trans (Nat.le_succ 3) hd4) (1 + (L : ℝ)⁻¹) s) γ) /
        (2 * (d : ℝ)) ^ N ≤
      Real.exp C * (renewalCountLaplaceTransform K (c * t) N) ^ γ := by
    exact happ.trans (mul_le_mul (uniform_cost C hC.le L N hNupper)
      (Real.rpow_le_rpow hnonneg hcomp hγ.le)
      (Real.rpow_nonneg hnonneg γ) (Real.exp_pos C).le)
  have hscaled := scaled_count_window_bound K C (1 - ε) (2 - 2 * γ) γ
    ((2 - 2 * γ) / (γ * (1 - ε))) c ha hs.le hγ hc.le hrγ L N hNlower
  rw [← sqrt_inv_eq_rpow L] at hscaled
  exact ((mul_le_mul_of_nonneg_left hmoment
    (Real.rpow_nonneg hL.le (2 - 2 * γ))).trans hscaled).trans_lt hηL

end
end LeanPractice.PathOverlap.Providers
