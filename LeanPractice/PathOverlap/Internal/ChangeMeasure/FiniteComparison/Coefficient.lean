module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.Directional
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.IntegerIntervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The coefficient uses initial inclusive cumulative masses, never an annulus. -/
open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
public section

theorem sqrt_ratio_of_quarter (a b l : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hl : 0 < l) (hquarter : l ≤ 4*b) :
    Real.sqrt a / Real.sqrt b ≤ 2 * Real.sqrt (a/l) := by
  have hscale : a/b ≤ 4*(a/l) := by
    apply (div_le_iff₀ hb).mpr
    have h := mul_le_mul_of_nonneg_left hquarter ha
    calc
      a ≤ (4*a*b)/l := (le_div_iff₀ hl).mpr (by nlinarith only [h])
      _ = 4*(a/l)*b := by ring
  have hs : Real.sqrt (a/b) ≤ 2*Real.sqrt (a/l) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [hscale, Real.sq_sqrt (div_nonneg ha hl.le)]
  rwa [Real.sqrt_div ha b] at hs

theorem coefficient_le (u : ℕ → ℝ) (c C cU CU : ℝ)
    (hc : 0 < c) (hC : 0 < C) (hcU : 0 < cU) (hCU : 0 < CU)
    (_hu : ∀ n, 0 ≤ u n)
    (hlo : ∀ n : ℕ, cU*Real.sqrt ((n:ℝ)+1) ≤ ∑t∈Finset.range (n+1),u t)
    (hhi : ∀ n : ℕ, (∑t∈Finset.range (n+1),u t) ≤ CU*Real.sqrt ((n:ℝ)+1))
    (L r : ℕ) (hL : 4 ≤ L) :
    ((3*C/c)*((∑t∈Finset.range (r+1),u t)/(∑t∈Finset.range (L/4+1),u t))) ≤
      (6*C*CU/(c*cU))*Real.sqrt (((r:ℝ)+1)/(L:ℝ)) := by
  let A := ∑t∈Finset.range (r+1),u t
  let B := ∑t∈Finset.range (L/4+1),u t
  have hA : A ≤ CU*Real.sqrt ((r:ℝ)+1) := hhi r
  have hB : cU*Real.sqrt ((L/4:ℕ)+1:ℝ) ≤ B := hlo (L/4)
  have hbase : 0 < cU*Real.sqrt ((L/4:ℕ)+1:ℝ) := by positivity
  have hBpos : 0 < B := hbase.trans_le hB
  have hfrac : A/B ≤ (CU*Real.sqrt ((r:ℝ)+1))/(cU*Real.sqrt ((L/4:ℕ)+1:ℝ)) := by
    apply (div_le_div_iff₀ hBpos hbase).mpr
    exact (mul_le_mul_of_nonneg_right hA hbase.le).trans
      (mul_le_mul_of_nonneg_left hB (by positivity))
  have hquarter : (L:ℝ) ≤ 4*((L/4:ℕ)+1:ℝ) := by
    exact_mod_cast (quarter_half_bounds L hL).2.2.2.2.le
  have hs := sqrt_ratio_of_quarter ((r:ℝ)+1) ((L/4:ℕ)+1:ℝ) (L:ℝ)
    (by positivity) (by positivity) (by exact_mod_cast (show 0<L by omega)) hquarter
  have he : (CU*Real.sqrt ((r:ℝ)+1))/(cU*Real.sqrt ((L/4:ℕ)+1:ℝ)) =
      (CU/cU)*(Real.sqrt ((r:ℝ)+1)/Real.sqrt ((L/4:ℕ)+1:ℝ)) := by ring
  calc
    _ ≤ (3*C/c)*((CU*Real.sqrt ((r:ℝ)+1))/(cU*Real.sqrt ((L/4:ℕ)+1:ℝ))) :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = (3*C/c)*((CU/cU)*(Real.sqrt ((r:ℝ)+1)/Real.sqrt ((L/4:ℕ)+1:ℝ))) := by rw [he]
    _ ≤ (3*C/c)*((CU/cU)*(2*Real.sqrt (((r:ℝ)+1)/(L:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
    _ = _ := by ring

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
