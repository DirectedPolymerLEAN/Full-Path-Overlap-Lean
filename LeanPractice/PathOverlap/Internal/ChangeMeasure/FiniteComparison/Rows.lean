module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.Directional
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.IntegerIntervals
import Lean.Elab.Tactic.Omega

/-! Exact row/column conversions; no positive-gap condition is imposed at zero. -/
open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
public section

theorem row_sum_eq (K u : ℕ → ℝ) (a R q : ℕ) (ha : a ≤ R) :
    (∑b∈Finset.Icc a R, u (b-a)*K (q-b)) =
      ∑t∈Finset.range (R-a+1),u t*K ((q-a)-t) := by
  rw [sum_Icc_eq_sum_range_add _ a R ha]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Nat.add_sub_cancel_left, Nat.sub_sub]

theorem row_short_sum_eq (K u : ℕ → ℝ) (a R q r : ℕ) (ha : a ≤ R)
    (hr : r ≤ R-a) :
    (∑b∈Finset.Icc a R, if b-a ≤ r then u (b-a)*K (q-b) else 0) =
      ∑t∈Finset.range (r+1),u t*K ((q-a)-t) := by
  rw [sum_Icc_eq_sum_range_add _ a R ha]
  simp only [Nat.add_sub_cancel_left, Nat.sub_sub]
  exact sum_range_if_le _ r (R-a) hr

theorem column_sum_eq (K u : ℕ → ℝ) (lo b p : ℕ) (hb : lo ≤ b) :
    (∑a∈Finset.Icc lo b,u (b-a)*K (a-p)) =
      ∑t∈Finset.range (b-lo+1),u t*K ((b-p)-t) := by
  rw [sum_Icc_eq_sum_range_reverse _ lo b hb]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t ≤ b := by have := Finset.mem_range.mp ht; omega
  simp only [Nat.sub_sub_self ht', Nat.sub_sub, Nat.add_comm]

theorem column_short_sum_eq (K u : ℕ → ℝ) (lo b p r : ℕ) (hb : lo ≤ b)
    (hr : r ≤ b-lo) :
    (∑a∈Finset.Icc lo b,if b-a ≤ r then u (b-a)*K (a-p) else 0) =
      ∑t∈Finset.range (r+1),u t*K ((b-p)-t) := by
  rw [sum_Icc_eq_sum_range_reverse _ lo b hb]
  calc
    _ = ∑t∈Finset.range (b-lo+1),if t ≤ r then u t*K ((b-p)-t) else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      have ht' : t ≤ b := by have := Finset.mem_range.mp ht; omega
      simp only [Nat.sub_sub_self ht', Nat.sub_sub, Nat.add_comm]
    _ = _ := sum_range_if_le _ r (b-lo) hr

theorem row_short_le (K u : ℕ → ℝ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hu : ∀n,0≤u n)
    (hlo : ∀n:ℕ,0<n → c/((n:ℝ)+1)^(3/2:ℝ)≤K n)
    (hhi : ∀n:ℕ,0<n → K n≤C/((n:ℝ)+1)^(3/2:ℝ))
    (Q a R q r : ℕ) (ha : a≤R) (hQ : Q≤R-a) (hD : 2*Q+1≤q-a)
    (hDH : R-a+1≤q-a) (hr : r≤Q)
    (hU : 0<∑t∈Finset.range (Q+1),u t) :
    (∑b∈Finset.Icc a R,if b-a≤r then u (b-a)*K (q-b) else 0) ≤
      ((3*C/c)*((∑t∈Finset.range (r+1),u t)/(∑t∈Finset.range (Q+1),u t)))*
        ∑b∈Finset.Icc a R,u (b-a)*K (q-b) := by
  rw [row_short_sum_eq K u a R q r ha (hr.trans hQ),row_sum_eq K u a R q ha]
  exact directional_short_le K u c C hc hC hu hlo hhi Q (q-a) (R-a) r hD hQ hDH hr hU

theorem column_short_le (K u : ℕ → ℝ) (c C : ℝ) (hc : 0<c) (hC : 0≤C)
    (hu : ∀n,0≤u n)
    (hlo : ∀n:ℕ,0<n → c/((n:ℝ)+1)^(3/2:ℝ)≤K n)
    (hhi : ∀n:ℕ,0<n → K n≤C/((n:ℝ)+1)^(3/2:ℝ))
    (Q lo b p r : ℕ) (hb : lo≤b) (hQ : Q≤b-lo) (hD : 2*Q+1≤b-p)
    (hDH : b-lo+1≤b-p) (hr : r≤Q)
    (hU : 0<∑t∈Finset.range (Q+1),u t) :
    (∑a∈Finset.Icc lo b,if b-a≤r then u (b-a)*K (a-p) else 0) ≤
      ((3*C/c)*((∑t∈Finset.range (r+1),u t)/(∑t∈Finset.range (Q+1),u t)))*
        ∑a∈Finset.Icc lo b,u (b-a)*K (a-p) := by
  rw [column_short_sum_eq K u lo b p r hb (hr.trans hQ),column_sum_eq K u lo b p hb]
  exact directional_short_le K u c C hc hC hu hlo hhi Q (b-p) (b-lo) r hD hQ hDH hr hU

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
