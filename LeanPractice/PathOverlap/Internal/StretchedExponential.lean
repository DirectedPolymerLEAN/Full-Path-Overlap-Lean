module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A summable tail bound for positive powers in an exponential. -/

open Filter
open scoped Topology

namespace LeanPractice.PathOverlap.Internal

public section

theorem tendsto_rpow_mul_exp_neg_rpow (a p s : ℝ) (ha : 0 < a) (hp : 0 < p) :
    Tendsto (fun x : ℝ => x ^ s * Real.exp (-a * x ^ p)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / p) a ha).comp
    (tendsto_rpow_atTop hp)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  change (x ^ p) ^ (s / p) * Real.exp (-a * x ^ p) = _
  rw [← Real.rpow_mul hx, mul_div_cancel₀ _ hp.ne']

theorem summable_nat_rpow_mul_exp_neg_nat_rpow (a p s : ℝ) (ha : 0 < a) (hp : 0 < p) :
    Summable (fun n : ℕ => (n : ℝ) ^ s * Real.exp (-a * (n : ℝ) ^ p)) := by
  have ht := (tendsto_rpow_mul_exp_neg_rpow a p (s + 2) ha hp).comp
    tendsto_natCast_atTop_atTop
  apply (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).of_norm_bounded_eventually_nat
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (0 : ℕ)] with n h hnpos
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hpos.le _) (Real.exp_pos _).le),
    Real.rpow_neg hpos.le, Real.rpow_two, inv_eq_one_div]
  apply (le_div_iff₀ (sq_pos_of_pos hpos)).2
  calc
    _ = (n : ℝ) ^ (s + 2) * Real.exp (-a * (n : ℝ) ^ p) := by
      rw [Real.rpow_add hpos, Real.rpow_two]
      ring
    _ ≤ 1 := h.le

theorem summable_exp_neg_nat_rpow (a p : ℝ) (ha : 0 < a) (hp : 0 < p) :
    Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ p)) := by
  have ht : Tendsto (fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-a * x ^ p)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / p) a ha).comp
      (tendsto_rpow_atTop hp)
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    change (x ^ p) ^ (2 / p) * Real.exp (-a * x ^ p) = _
    rw [← Real.rpow_mul hx, mul_div_cancel₀ _ hp.ne']
  have hn := ht.comp tendsto_natCast_atTop_atTop
  apply (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).of_norm_bounded_eventually_nat
  filter_upwards [hn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (0 : ℕ)] with n h hnpos
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  rw [Real.rpow_neg hpos.le, Real.rpow_two]
  rw [inv_eq_one_div]
  apply (le_div_iff₀ (sq_pos_of_pos hpos)).2
  change _ * (n : ℝ) ^ 2 ≤ 1
  simpa only [Function.comp_apply, Real.rpow_two, mul_comm] using h.le

end
end LeanPractice.PathOverlap.Internal
