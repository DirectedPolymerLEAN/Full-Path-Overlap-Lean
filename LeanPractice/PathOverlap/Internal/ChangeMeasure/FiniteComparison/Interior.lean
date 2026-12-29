module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.Rows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! Forward and reverse half-block comparisons, retaining their factor two. -/
open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
public section

theorem interior_short_le (K u : ℕ → ℝ) (c C : ℝ) (hc : 0<c) (hC : 0≤C)
    (hu : ∀n,0≤u n)
    (hlo : ∀n:ℕ,0<n → c/((n:ℝ)+1)^(3/2:ℝ)≤K n)
    (hhi : ∀n:ℕ,0<n → K n≤C/((n:ℝ)+1)^(3/2:ℝ))
    (L s p q r : ℕ) (hL : 4≤L) (hp : p≤s) (hq : s+L+1≤q) (hr : r≤L/4)
    (hU : 0<∑t∈Finset.range (L/4+1),u t) :
    (∑a∈Finset.Icc (s+1) (s+L),∑b∈Finset.Icc a (s+L),
      if b-a≤r then K (a-p)*u (b-a)*K (q-b) else 0) ≤
      2*((3*C/c)*((∑t∈Finset.range (r+1),u t)/(∑t∈Finset.range (L/4+1),u t)))*
        ∑a∈Finset.Icc (s+1) (s+L),∑b∈Finset.Icc a (s+L),
          K (a-p)*u (b-a)*K (q-b) := by
  let beta := (3*C/c)*((∑t∈Finset.range (r+1),u t)/(∑t∈Finset.range (L/4+1),u t))
  let w := fun a b => K (a-p)*u (b-a)*K (q-b)
  let F := fun a b => if b-a≤r then w a b else 0
  let A := fun a b => if a≤s+L/2 then F a b else 0
  let B := fun a b => if a≤s+L/2 then 0 else F a b
  have hquarter := quarter_half_bounds L hL
  have hk (n : ℕ) (hn : 0<n) : 0≤K n :=
    (div_nonneg hc.le (Real.rpow_nonneg (by positivity) _)).trans (hlo n hn)
  have hw (a b : ℕ) (ha : s+1≤a) (hab : a≤b) (hb : b≤s+L) : 0≤w a b := by
    exact mul_nonneg (mul_nonneg (hk (a-p) (by omega)) (hu (b-a)))
      (hk (q-b) (by omega))
  have hF (a b : ℕ) (ha : s+1≤a) (hab : a≤b) (hb : b≤s+L) : 0≤F a b :=
    ite_nonneg (hw a b ha hab hb) le_rfl
  have hbeta : 0≤beta :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hC) hc.le)
      (div_nonneg (Finset.sum_nonneg (fun t _ => hu t)) hU.le)
  have hfirst :
      (∑a∈Finset.Icc (s+1) (s+L),∑b∈Finset.Icc a (s+L),A a b) ≤
        beta*∑a∈Finset.Icc (s+1) (s+L),∑b∈Finset.Icc a (s+L),w a b := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    obtain ⟨ha0,haR⟩ := Finset.mem_Icc.mp ha
    by_cases ham : a≤s+L/2
    · have hrow := row_short_le K u c C hc hC hu hlo hhi (L/4) a (s+L) q r
        haR (by omega) (by omega) (by omega) hr hU
      have h := mul_le_mul_of_nonneg_left hrow (hk (a-p) (by omega))
      simpa only [A,F,w,beta,ite_eq_left ham,Finset.mul_sum,mul_ite,mul_zero,
        mul_assoc,mul_left_comm,mul_comm] using h
    · have hz : (∑b∈Finset.Icc a (s+L),A a b)=0 := by
        apply Finset.sum_eq_zero
        intro b _
        exact ite_eq_right ham
      rw [hz]
      exact mul_nonneg hbeta (Finset.sum_nonneg (fun b hb =>
        hw a b ha0 (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2))
  have hsecond :
      (∑a∈Finset.Icc (s+1) (s+L),∑b∈Finset.Icc a (s+L),B a b) ≤
        beta*∑a∈Finset.Icc (s+1) (s+L),∑b∈Finset.Icc a (s+L),w a b := by
    rw [sum_triangular_Icc B, sum_triangular_Icc w, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨hb0,hbR⟩ := Finset.mem_Icc.mp hb
    by_cases hbm : b≤s+L/2
    · have hz : (∑a∈Finset.Icc (s+1) b,B a b)=0 := by
        apply Finset.sum_eq_zero
        intro a ha
        exact ite_eq_left ((Finset.mem_Icc.mp ha).2.trans hbm)
      rw [hz]
      exact mul_nonneg hbeta (Finset.sum_nonneg (fun a ha =>
        hw a b (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2 hbR))
    · have hcol := column_short_le K u c C hc hC hu hlo hhi (L/4) (s+1) b p r
        hb0 (by omega) (by omega) (by omega) hr hU
      have h := mul_le_mul_of_nonneg_left hcol (hk (q-b) (by omega))
      calc
        _ ≤ ∑a∈Finset.Icc (s+1) b,F a b := by
          apply Finset.sum_le_sum
          intro a ha
          dsimp only [B]
          split
          · exact hF a b (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2 hbR
          · exact le_rfl
        _ ≤ _ := by
          simpa only [F,w,beta,Finset.mul_sum,mul_ite,mul_zero,
            mul_assoc,mul_left_comm,mul_comm] using h
  change (∑a∈Finset.Icc (s+1) (s+L),∑b∈Finset.Icc a (s+L),F a b) ≤
    2*beta*∑a∈Finset.Icc (s+1) (s+L),∑b∈Finset.Icc a (s+L),w a b
  have he : (∑a∈Finset.Icc (s+1) (s+L),∑b∈Finset.Icc a (s+L),F a b) =
      (∑a∈Finset.Icc (s+1) (s+L),∑b∈Finset.Icc a (s+L),A a b)+
      (∑a∈Finset.Icc (s+1) (s+L),∑b∈Finset.Icc a (s+L),B a b) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    dsimp only [A,B]
    split <;> simp only [zero_add,add_zero]
  calc
    _ = _ := he
    _ ≤ _ := add_le_add hfirst hsecond
    _ = _ := by ring

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
