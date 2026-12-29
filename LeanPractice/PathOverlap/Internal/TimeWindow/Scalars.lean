module

public import LeanPractice.PathOverlap.Internal.RenewalDecay.ScalarLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Scalar exponents, positive integer ceiling endpoints and the vanishing tilt
used in the approved integer time-window estimate. -/

open Filter
namespace LeanPractice.PathOverlap.Internal.TimeWindow
public section

theorem window_exponents (ε γ : ℝ) (hε : 0 < ε) (hεh : ε < 1 / 2)
    (hγ : 0 < γ) (hγ1 : γ < 1)
    (hc : 2 - 2 * γ < γ * (1 / 2 - ε)) :
    0 < 1 - ε ∧ 1 - ε < 1 ∧ 0 < 2 - 2 * γ ∧
      0 < 1 / (2 * (1 - ε)) ∧
      0 < (2 - 2 * γ) / (γ * (1 - ε)) ∧
      1 / (2 * (1 - ε)) < 1 - (2 - 2 * γ) / (γ * (1 - ε)) ∧
      1 - (2 - 2 * γ) / (γ * (1 - ε)) < 1 := by
  have ha : 0 < 1 - ε := by linarith only [hεh]
  have hs : 0 < 2 - 2 * γ := by linarith only [hγ1]
  have hga : 0 < γ * (1 - ε) := mul_pos hγ ha
  have hr : 0 < (2 - 2 * γ) / (γ * (1 - ε)) := div_pos hs hga
  refine ⟨ha, by linarith only [hε], hs, div_pos zero_lt_one (mul_pos zero_lt_two ha),
    hr, ?_, by linarith only [hr]⟩
  rw [lt_sub_iff_add_lt]
  have he : 1 / (2 * (1 - ε)) + (2 - 2 * γ) / (γ * (1 - ε)) =
      (γ / 2 + (2 - 2 * γ)) / (γ * (1 - ε)) := by
    field_simp
  rw [he, div_lt_iff₀ hga]
  nlinarith only [hc]

/-- The positive integer ceiling of the real lower endpoint. -/
@[expose] noncomputable def lowerEndpoint (a : ℝ) (L : ℕ+) : ℕ+ :=
  ⟨⌈(L : ℝ) ^ a⌉₊, Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr L.pos) a)⟩

theorem lower_endpoint_ge (a : ℝ) (L : ℕ+) :
    (L : ℝ) ^ a ≤ (lowerEndpoint a L : ℝ) := Nat.le_ceil _

theorem lower_endpoint_le (a : ℝ) (L : ℕ+) (N : ℕ)
    (hN : (L : ℝ) ^ a ≤ (N : ℝ)) : (lowerEndpoint a L : ℕ) ≤ N :=
  Nat.ceil_le.mpr hN

theorem lower_endpoint_tendsto (a : ℝ) (ha : 0 < a) :
    Tendsto (lowerEndpoint a) atTop atTop := by
  have h := (tendsto_rpow_atTop ha).comp RenewalDecay.positive_horizon_tendsto
  apply tendsto_atTop.2
  intro M
  filter_upwards [h.eventually (eventually_ge_atTop (M : ℝ))] with L hL
  have hle := hL.trans (lower_endpoint_ge a L)
  exact_mod_cast hle

theorem endpoint_penalty_le (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (L : ℕ+) :
    c * (lowerEndpoint a L : ℝ) ^ (-(1 / (2 * a))) ≤
      c * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr L.pos
  have hδ : 0 ≤ 1 / (2 * a) := div_nonneg zero_le_one (mul_nonneg zero_le_two ha.le)
  have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hL a)
    (lower_endpoint_ge a L) (neg_nonpos.mpr hδ)
  have he : a * (-(1 / (2 * a))) = -(1 / 2 : ℝ) := by
    field_simp
  rw [← Real.rpow_mul hL.le, he] at hpow
  exact mul_le_mul_of_nonneg_left hpow hc

theorem endpoint_weight_le (a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) (L : ℕ+) :
    (L : ℝ) ^ s ≤ (lowerEndpoint a L : ℝ) ^ (s / a) := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr L.pos
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hL.le a)
    (lower_endpoint_ge a L) (div_nonneg hs ha.le)
  have he : a * (s / a) = s := by field_simp
  rwa [← Real.rpow_mul hL.le, he] at hpow

theorem sqrt_inv_eq_rpow (L : ℕ+) :
    Real.sqrt ((L : ℝ)⁻¹) = (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem sqrt_inv_tendsto :
    Tendsto (fun L : ℕ+ => Real.sqrt ((L : ℝ)⁻¹)) atTop (nhds 0) := by
  simpa only [Function.comp_def, sqrt_inv_eq_rpow] using
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))).comp
      RenewalDecay.positive_horizon_tendsto

theorem uniform_cost (C : ℝ) (hC : 0 ≤ C) (L : ℕ+) (N : ℕ)
    (hNL : N ≤ (L : ℕ)) :
    Real.exp (C * (N : ℝ) * Real.sqrt ((L : ℝ)⁻¹) ^ 2) ≤ Real.exp C := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr L.pos
  apply Real.exp_le_exp.mpr
  rw [Real.sq_sqrt (inv_nonneg.mpr hL.le)]
  have hNLr : (N : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hNL
  calc
    C * (N : ℝ) * (L : ℝ)⁻¹ = C * ((N : ℝ) / (L : ℝ)) := by ring
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left ((div_le_one hL).mpr hNLr) hC
    _ = C := mul_one C

end
end LeanPractice.PathOverlap.Internal.TimeWindow
