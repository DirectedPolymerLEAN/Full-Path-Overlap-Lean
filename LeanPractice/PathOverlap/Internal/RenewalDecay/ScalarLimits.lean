module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import LeanPractice.PathOverlap.Internal.StretchedExponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The exponent choices, integer thresholds and scalar limits in renewal decay. -/

open Filter

namespace LeanPractice.PathOverlap.Internal.RenewalDecay
public section

theorem positive_horizon_tendsto :
    Tendsto (fun N : ℕ+ => (N : ℝ)) atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact h.comp tendsto_PNat_val_atTop_atTop

theorem exists_decay_exponents (δ₁ δ₂ : ℝ)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < 1) :
    ∃ δ₃ q : ℝ, δ₁ < δ₃ ∧ δ₃ < δ₂ ∧ 0 < q ∧ q < 1 ∧
      1 - δ₂ + δ₃ - q < 0 := by
  obtain ⟨δ₃, hδ₁₃, hδ₃₂⟩ := exists_between hδ₁₂
  have he : 1 + δ₃ - δ₂ < 1 := by linarith only [hδ₃₂]
  obtain ⟨q, hq, hq1⟩ := exists_between he
  refine ⟨δ₃, q, hδ₁₃, hδ₃₂, ?_, hq1, ?_⟩
  · linarith only [hq, hδ₁₃, hδ₁, hδ₂]
  · linarith only [hq]

theorem eventually_count_threshold (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ N : ℕ+ in atTop,
      0 < ⌊(N : ℝ) ^ δ⌋₊ ∧
      ⌊(N : ℝ) ^ δ⌋₊ ≤ (N : ℕ) ∧
      (⌊(N : ℝ) ^ δ⌋₊ : ℝ) ≤ (N : ℝ) ^ δ ∧
      (N : ℝ) ^ δ / 2 ≤ (⌊(N : ℝ) ^ δ⌋₊ : ℝ) := by
  have htop := (tendsto_rpow_atTop hδ0).comp positive_horizon_tendsto
  filter_upwards [htop.eventually (eventually_ge_atTop (2 : ℝ))] with N h2
  dsimp only [Function.comp_apply] at h2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt N.pos
  have hle : (N : ℝ) ^ δ ≤ (N : ℝ) := by
    calc
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hδ1.le
      _ = _ := Real.rpow_one _
  refine ⟨Nat.floor_pos.mpr (by linarith only [h2]),
    Nat.floor_le_of_le hle, Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _), ?_⟩
  have hf := Nat.lt_floor_add_one ((N : ℝ) ^ δ)
  linarith only [h2, hf]

theorem weighted_stretched_exponential_tendsto (u v w : ℝ)
    (hv : 0 < v) (hw : 0 < w) :
    Tendsto (fun N : ℕ+ => (N : ℝ) ^ u * Real.exp (-v * (N : ℝ) ^ w))
      atTop (nhds 0) := by
  simpa only [Function.comp_def] using
    (Internal.tendsto_rpow_mul_exp_neg_rpow v w u hv hw).comp positive_horizon_tendsto

theorem weighted_threshold_polynomial_tendsto (B u δ q : ℝ)
    (hB : 0 ≤ B) (he : u + δ - q < 0) :
    Tendsto
      (fun N : ℕ+ => (N : ℝ) ^ u *
        ((⌊(N : ℝ) ^ δ⌋₊ : ℝ) * B * (N : ℝ) ^ (-q)))
      atTop (nhds 0) := by
  have hepos : 0 < -(u + δ - q) := neg_pos.mpr he
  have hpow : Tendsto (fun N : ℕ+ => (N : ℝ) ^ (u + δ - q)) atTop (nhds 0) := by
    simpa only [Function.comp_def, neg_neg] using (tendsto_rpow_neg_atTop hepos).comp positive_horizon_tendsto
  have hlim : Tendsto (fun N : ℕ+ => B * (N : ℝ) ^ (u + δ - q)) atTop (nhds 0) := by
    simpa only [mul_zero] using hpow.const_mul B
  apply squeeze_zero (fun N => by positivity) (fun N => ?_) hlim
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  have hf : (⌊(N : ℝ) ^ δ⌋₊ : ℝ) ≤ (N : ℝ) ^ δ :=
    Nat.floor_le (Real.rpow_nonneg hN.le _)
  calc
    _ ≤ (N : ℝ) ^ u * ((N : ℝ) ^ δ * B * (N : ℝ) ^ (-q)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hB)
          (Real.rpow_nonneg hN.le _)) (Real.rpow_nonneg hN.le _)
    _ = B * (N : ℝ) ^ (u + δ - q) := by
      calc
        _ = B * (((N : ℝ) ^ u * (N : ℝ) ^ δ) * (N : ℝ) ^ (-q)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hN, ← Real.rpow_add hN, sub_eq_add_neg]

theorem weighted_threshold_exponential_tendsto (u c δ₁ δ₃ : ℝ)
    (hc : 0 < c) (hδ0 : 0 < δ₃) (hδ1 : δ₃ < 1) (hdiff : δ₁ < δ₃) :
    Tendsto
      (fun N : ℕ+ => (N : ℝ) ^ u *
        Real.exp (-(c * (N : ℝ) ^ (-δ₁)) * (⌊(N : ℝ) ^ δ₃⌋₊ : ℝ)))
      atTop (nhds 0) := by
  have hlim := weighted_stretched_exponential_tendsto u (c / 2) (δ₃ - δ₁)
    (half_pos hc) (sub_pos.mpr hdiff)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun N => by positivity)) ?_ hlim
  filter_upwards [eventually_count_threshold δ₃ hδ0 hδ1] with N hNfloor
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hN.le _)
  apply Real.exp_le_exp.mpr
  have hprod := mul_le_mul_of_nonneg_left hNfloor.2.2.2
    (mul_nonneg hc.le (Real.rpow_nonneg hN.le (-δ₁)))
  have heq : (c * (N : ℝ) ^ (-δ₁)) * ((N : ℝ) ^ δ₃ / 2) =
      (c / 2) * (N : ℝ) ^ (δ₃ - δ₁) := by
    calc
      _ = (c / 2) * ((N : ℝ) ^ (-δ₁) * (N : ℝ) ^ δ₃) := by ring
      _ = _ := by
        rw [← Real.rpow_add hN]
        congr 2
        ring
  rw [heq] at hprod
  linarith only [hprod]

theorem weighted_threshold_bound_tendsto (B c δ₁ δ₂ δ₃ q : ℝ)
    (hB : 0 ≤ B) (hc : 0 < c) (hδ0 : 0 < δ₃) (hδ1 : δ₃ < 1)
    (hdiff : δ₁ < δ₃) (he : 1 - δ₂ + δ₃ - q < 0) :
    Tendsto
      (fun N : ℕ+ => (N : ℝ) ^ (1 - δ₂) *
        ((⌊(N : ℝ) ^ δ₃⌋₊ : ℝ) * B * (N : ℝ) ^ (-q) +
          Real.exp (-(c * (N : ℝ) ^ (-δ₁)) * (⌊(N : ℝ) ^ δ₃⌋₊ : ℝ))))
      atTop (nhds 0) := by
  have h := (weighted_threshold_polynomial_tendsto B (1 - δ₂) δ₃ q hB he).add
    (weighted_threshold_exponential_tendsto (1 - δ₂) c δ₁ δ₃ hc hδ0 hδ1 hdiff)
  simpa only [mul_add, zero_add] using h

end
end LeanPractice.PathOverlap.Internal.RenewalDecay
