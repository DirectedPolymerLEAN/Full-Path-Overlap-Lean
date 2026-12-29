module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.Interior
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.Terminal
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.Coefficient
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! The literal source coefficients:2*B0 for interiors, B0 for terminals,
where B0=6*C*CU/(c*cU). These use only initial inclusive cumulative bounds. -/
open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
public section

theorem interior_short_le_sqrt (K u : ℕ → ℝ) (c C cU CU : ℝ)
    (hc : 0<c) (hC : 0<C) (hcU : 0<cU) (hCU : 0<CU) (hu : ∀n,0≤u n)
    (hKlo : ∀n:ℕ,0<n → c/((n:ℝ)+1)^(3/2:ℝ)≤K n)
    (hKhi : ∀n:ℕ,0<n → K n≤C/((n:ℝ)+1)^(3/2:ℝ))
    (hUlo : ∀n:ℕ,cU*Real.sqrt ((n:ℝ)+1)≤∑t∈Finset.range (n+1),u t)
    (hUhi : ∀n:ℕ,(∑t∈Finset.range (n+1),u t)≤CU*Real.sqrt ((n:ℝ)+1))
    (L s p q r : ℕ) (hL : 4≤L) (hp : p≤s) (hq : s+L+1≤q) (hr : r≤L/4) :
    (∑a∈Finset.Icc (s+1) (s+L),∑b∈Finset.Icc a (s+L),
      if b-a≤r then K (a-p)*u (b-a)*K (q-b) else 0) ≤
      2*((6*C*CU/(c*cU))*Real.sqrt (((r:ℝ)+1)/(L:ℝ)))*
        ∑a∈Finset.Icc (s+1) (s+L),∑b∈Finset.Icc a (s+L),
          K (a-p)*u (b-a)*K (q-b) := by
  have hU : 0<∑t∈Finset.range (L/4+1),u t :=
    (mul_pos hcU (Real.sqrt_pos.mpr (by positivity))).trans_le (hUlo (L/4))
  have h := interior_short_le K u c C hc hC.le hu hKlo hKhi L s p q r hL hp hq hr hU
  apply h.trans
  apply mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (coefficient_le u c C cU CU hc hC hcU hCU hu hUlo hUhi L r hL)
      (by norm_num))
  apply Finset.sum_nonneg
  intro a ha
  apply Finset.sum_nonneg
  intro b hb
  have hap : 0<a-p := by have := (Finset.mem_Icc.mp ha).1; omega
  have hqb : 0<q-b := by have := (Finset.mem_Icc.mp hb).2; omega
  have hka : 0≤K (a-p) :=
    (div_nonneg hc.le (Real.rpow_nonneg (by positivity) _)).trans (hKlo _ hap)
  have hkb : 0≤K (q-b) :=
    (div_nonneg hc.le (Real.rpow_nonneg (by positivity) _)).trans (hKlo _ hqb)
  exact mul_nonneg (mul_nonneg hka (hu _)) hkb

theorem terminal_short_le_sqrt (K u : ℕ → ℝ) (c C cU CU : ℝ)
    (hc : 0<c) (hC : 0<C) (hcU : 0<cU) (hCU : 0<CU) (hu : ∀n,0≤u n)
    (hKlo : ∀n:ℕ,0<n → c/((n:ℝ)+1)^(3/2:ℝ)≤K n)
    (hKhi : ∀n:ℕ,0<n → K n≤C/((n:ℝ)+1)^(3/2:ℝ))
    (hUlo : ∀n:ℕ,cU*Real.sqrt ((n:ℝ)+1)≤∑t∈Finset.range (n+1),u t)
    (hUhi : ∀n:ℕ,(∑t∈Finset.range (n+1),u t)≤CU*Real.sqrt ((n:ℝ)+1))
    (L s p r : ℕ) (hL : 4≤L) (hp : p≤s) (hr : r≤L/4) :
    (∑a∈Finset.Icc (s+1) (s+L),
      if s+L-a≤r then K (a-p)*u (s+L-a) else 0) ≤
      ((6*C*CU/(c*cU))*Real.sqrt (((r:ℝ)+1)/(L:ℝ)))*
        ∑a∈Finset.Icc (s+1) (s+L),K (a-p)*u (s+L-a) := by
  have hU : 0<∑t∈Finset.range (L/4+1),u t :=
    (mul_pos hcU (Real.sqrt_pos.mpr (by positivity))).trans_le (hUlo (L/4))
  have h := terminal_short_le K u c C hc hC.le hu hKlo hKhi L s p r hL hp hr hU
  apply h.trans
  apply mul_le_mul_of_nonneg_right (coefficient_le u c C cU CU hc hC hcU hCU hu hUlo hUhi L r hL)
  apply Finset.sum_nonneg
  intro a ha
  have hap : 0<a-p := by have := (Finset.mem_Icc.mp ha).1; omega
  have hka : 0≤K (a-p) :=
    (div_nonneg hc.le (Real.rpow_nonneg (by positivity) _)).trans (hKlo _ hap)
  exact mul_nonneg hka (hu _)

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
