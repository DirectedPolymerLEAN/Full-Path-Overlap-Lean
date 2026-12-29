module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.GapBounds
public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.KernelTail
import Mathlib.Tactic

/-!
# Two-sided tails for the actual three-dimensional gap law

The lower bound reuses the completed finite-interval argument. The upper bound
uses the independently certified scalar power-tail estimate. Both constants are
fixed before the tail index and before every later tilt parameter.
-/

open LeanPractice.PathOverlap.Providers
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- The strictly positive actual tail has the inverse-square-root bounds needed
by the finite-convolution estimate, including age zero. -/
theorem three_dimensional_gap_tail_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
      c / Real.sqrt ((n : ℝ) + 1) ≤ renewalGapTail threeDimensionalRenewalGap n ∧
        renewalGapTail threeDimensionalRenewalGap n ≤ C / Real.sqrt ((n : ℝ) + 1) := by
  let G := (walkCollisionGreenFunction (by decide : 0 < 3)).toReal
  let U : ℝ := 1458 / G
  have hG : 0 < G := walkCollisionGreenFunction_toReal_pos (by decide) (by decide)
  have hU : 0 < U := by dsimp only [U]; positivity
  refine ⟨1 / (256 * G), 3 * U, by positivity, by positivity, ?_⟩
  intro n
  have hsqrt : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · have h := renewalGapTail_lower_weighted threeDimensionalRenewalGap
      (fun k hk => (threeDimensionalRenewalGap_pos k hk).le)
      threeDimensionalRenewalGap_summable (64 * G) (by positivity)
      (fun k _ => three_dimensional_gap_lower_weighted k) n
    apply (div_le_iff₀ hsqrt).mpr
    apply (div_le_iff₀ (by positivity : 0 < 256 * G)).mpr
    nlinarith only [h]
  · let s : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    have hs : (0 : ℝ) < s := Nat.cast_pos.mpr s.pos
    obtain ⟨hps, hpb⟩ := ConstrainedSummability.shifted_power_tail_bound (3 / 2) (by norm_num) s
    have hexponent : (1 - 3 / 2 : ℝ) = -(1 / 2) := by norm_num
    have hcoefficient : (1 + (3 / 2 - 1)⁻¹ : ℝ) = 3 := by norm_num
    have hrpow : Real.rpow (s : ℝ) (1 - 3 / 2) = (Real.sqrt (s : ℝ))⁻¹ := by
      rw [hexponent, Real.rpow_eq_pow, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
    rw [hcoefficient, hrpow] at hpb
    have hsum : (∑' k : ℕ, threeDimensionalRenewalGap (n + k + 1)) ≤
        U * ∑' k : ℕ, Real.rpow ((k + (s : ℕ) : ℕ) : ℝ) (-(3 / 2 : ℝ)) := by
      have hmul := (hps.hasSum.mul_left U).tsum_eq
      calc
        _ ≤ ∑' k : ℕ, U * Real.rpow ((k + (s : ℕ) : ℕ) : ℝ) (-(3 / 2 : ℝ)) := by
          apply (renewalGapTail_summable threeDimensionalRenewalGap
            threeDimensionalRenewalGap_summable n).tsum_le_tsum _ (hps.mul_left U)
          intro k
          have h := three_dimensional_gap_power_upper ⟨n + k + 1, by omega⟩
          simpa only [PNat.mk_coe, s, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
        _ = _ := hmul
    calc
      renewalGapTail threeDimensionalRenewalGap n ≤
          U * ∑' k : ℕ, Real.rpow ((k + (s : ℕ) : ℕ) : ℝ) (-(3 / 2 : ℝ)) := hsum
      _ ≤ U * (3 * (Real.sqrt (s : ℝ))⁻¹) := mul_le_mul_of_nonneg_left hpb hU.le
      _ = (3 * U) / Real.sqrt ((n : ℝ) + 1) := by
        simp only [s, PNat.mk_coe, Nat.cast_add, Nat.cast_one]
        ring

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
