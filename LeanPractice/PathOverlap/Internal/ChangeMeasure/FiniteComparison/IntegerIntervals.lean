module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-! Integer interval bijections and quarter/half inequalities. -/
open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
public section

theorem quarter_half_bounds (L : ℕ) (hL : 4 ≤ L) :
    1 ≤ L / 4 ∧ 2 * (L / 4) ≤ L / 2 ∧ 2 * (L / 2) ≤ L ∧
      L / 2 + L / 4 ≤ L ∧ L < 4 * (L / 4 + 1) := by omega

theorem sum_Icc_eq_sum_range_add (F : ℕ → ℝ) (a R : ℕ) (h : a ≤ R) :
    (∑ k ∈ Finset.Icc a R, F k) =
      ∑ t ∈ Finset.range (R - a + 1), F (a + t) := by
  symm
  apply Finset.sum_bij (fun t _ => a + t)
  · intro t ht
    have := Finset.mem_range.mp ht
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro t _ v _ he
    omega
  · intro k hk
    obtain ⟨hak,hkR⟩ := Finset.mem_Icc.mp hk
    exact ⟨k-a, Finset.mem_range.mpr (by omega), by omega⟩
  · intro t _
    rfl

theorem sum_Icc_eq_sum_range_reverse (F : ℕ → ℝ) (a R : ℕ) (h : a ≤ R) :
    (∑ k ∈ Finset.Icc a R, F k) =
      ∑ t ∈ Finset.range (R - a + 1), F (R - t) := by
  symm
  apply Finset.sum_bij (fun t _ => R - t)
  · intro t ht
    have := Finset.mem_range.mp ht
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro t ht v hv he
    have := Finset.mem_range.mp ht
    have := Finset.mem_range.mp hv
    omega
  · intro k hk
    obtain ⟨hak,hkR⟩ := Finset.mem_Icc.mp hk
    exact ⟨R-k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro t _
    rfl

theorem sum_range_if_le (F : ℕ → ℝ) (r H : ℕ) (hr : r ≤ H) :
    (∑ t ∈ Finset.range (H+1), if t ≤ r then F t else 0) =
      ∑ t ∈ Finset.range (r+1), F t := by
  rw [← Finset.sum_filter]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_triangular_Icc (F : ℕ → ℕ → ℝ) (lo R : ℕ) :
    (∑ a ∈ Finset.Icc lo R, ∑ b ∈ Finset.Icc a R, F a b) =
      ∑ b ∈ Finset.Icc lo R, ∑ a ∈ Finset.Icc lo b, F a b := by
  have left (a : ℕ) (ha : a ∈ Finset.Icc lo R) :
      (∑ b ∈ Finset.Icc a R, F a b) =
        ∑ b ∈ Finset.Icc lo R, if a ≤ b then F a b else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext b
    have := Finset.mem_Icc.mp ha
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  calc
    _ = ∑ a ∈ Finset.Icc lo R,
        ∑ b ∈ Finset.Icc lo R, if a ≤ b then F a b else 0 :=
      Finset.sum_congr rfl (fun a ha => left a ha)
    _ = ∑ b ∈ Finset.Icc lo R,
        ∑ a ∈ Finset.Icc lo R, if a ≤ b then F a b else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [← Finset.sum_filter]
      congr 1
      ext a
      have := Finset.mem_Icc.mp hb
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
