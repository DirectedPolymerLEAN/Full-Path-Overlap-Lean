module

public import LeanPractice.PathOverlap.Internal.TimeWindow.Scalars
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integer endpoint and finite power-sum estimates used in the early/late
split of Birkner--Sun (2010), equation4.25. Mathlib supplies the monotone
sum/integral comparison and the integrability and integral of a real power. -/

open scoped BigOperators Classical
open Filter MeasureTheory Set
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem sum_succ_negative_power_le (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ (-(4 / 5 : ℝ))) ≤
      5 * (n : ℝ) ^ (1 / 5 : ℝ) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(4 / 5 : ℝ)))
      (Ioc 0 (0 + (n : ℝ))) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num : -(4 / 5 : ℝ) ≤ 0)).mono
      (fun _ hx => hx.1)
  have hint : IntegrableOn (fun x : ℝ => x ^ (-(4 / 5 : ℝ)))
      (Icc 0 (0 + (n : ℝ))) volume := by
    simpa only [zero_add] using
      (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg n)).mp
        (intervalIntegral.intervalIntegrable_rpow'
          (a := 0) (b := (n : ℝ)) (by norm_num : -1 < -(4 / 5 : ℝ)))
  have hsum := hanti.sum_le_integral_of_integrableOn hint
  simp only [zero_add] at hsum
  refine hsum.trans_eq ?_
  rw [integral_rpow (Or.inl (by norm_num : -1 < -(4 / 5 : ℝ)))]
  norm_num [div_eq_mul_inv, mul_comm]

theorem sum_reverse_negative_power_le (n : ℕ) :
    (∑ i ∈ Finset.range n, ((n - i : ℕ) : ℝ) ^ (-(4 / 5 : ℝ))) ≤
      6 * (n : ℝ) ^ (1 / 5 : ℝ) := by
  have he : (∑ i ∈ Finset.range n, ((n - i : ℕ) : ℝ) ^ (-(4 / 5 : ℝ))) =
      ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ (-(4 / 5 : ℝ)) := by
    rw [← Finset.sum_range_reflect (fun i => ((i + 1 : ℕ) : ℝ) ^ (-(4 / 5 : ℝ))) n]
    apply Finset.sum_congr rfl
    intro i hi
    have hei : n - i = n - 1 - i + 1 := by
      have hi' := Finset.mem_range.mp hi
      omega
    rw [hei]
  rw [he]
  exact (sum_succ_negative_power_le n).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (5 : ℝ) ≤ 6)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _))

theorem lower_endpoint_le_self (L : ℕ+) :
    (TimeWindow.lowerEndpoint (3 / 4 : ℝ) L : ℕ) ≤ (L : ℕ) := by
  apply TimeWindow.lower_endpoint_le
  have hL : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast L.pos
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3 / 4 : ℝ) ≤ 1)

theorem lower_endpoint_le_twice_power (L : ℕ+) :
    (TimeWindow.lowerEndpoint (3 / 4 : ℝ) L : ℝ) ≤ 2 * (L : ℝ) ^ (3 / 4 : ℝ) := by
  have hL : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast L.pos
  have hpow : 1 ≤ (L : ℝ) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow hL (by norm_num)
  have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity : 0 ≤ (L : ℝ))
    (3 / 4 : ℝ))
  change ((⌈(L : ℝ) ^ (3 / 4 : ℝ)⌉₊ : ℕ) : ℝ) ≤ _
  linarith only [hceil, hpow]

theorem early_index_lt_power (L : ℕ+) (i : ℕ)
    (hi : i < (TimeWindow.lowerEndpoint (3 / 4 : ℝ) L : ℕ)) :
    (i : ℝ) < (L : ℝ) ^ (3 / 4 : ℝ) := by
  exact Nat.lt_ceil.mp hi

theorem half_scale_eventually :
    ∀ᶠ L : ℕ+ in atTop, (L : ℝ) ^ (3 / 4 : ℝ) ≤ (L : ℝ) / 2 := by
  have hlimit : Tendsto (fun L : ℕ+ => (L : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 4 : ℝ))).comp
      RenewalDecay.positive_horizon_tendsto
  filter_upwards [hlimit.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with L hLhalf
  have hL : (0 : ℝ) < (L : ℝ) := by positivity
  calc
    (L : ℝ) ^ (3 / 4 : ℝ) = (L : ℝ) * (L : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [show (3 / 4 : ℝ) = 1 + -(1 / 4 : ℝ) by norm_num,
        Real.rpow_add hL, Real.rpow_one]
    _ ≤ (L : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hLhalf.le hL.le
    _ = (L : ℝ) / 2 := by ring

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
