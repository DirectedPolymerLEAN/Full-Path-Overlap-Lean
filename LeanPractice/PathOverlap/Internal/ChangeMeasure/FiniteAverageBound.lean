module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Finite averaging of a pointwise upper bound followed by bounds on each
summand. The functions being summed may be signed; only multipliers need signs. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem finite_average_le_sum_of_bounds {α β : Type*} [Fintype α] [Fintype β]
    (g F : α → ℝ) (H : α → β → ℝ) (B : β → ℝ) (D C : ℝ)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hg : ∀ s, 0 ≤ g s)
    (hpoint : ∀ s, F s ≤ C * ∑ x : β, H s x)
    (havg : ∀ x, (∑ s : α, g s * H s x) / D ≤ B x) :
    (∑ s : α, g s * F s) / D ≤ C * ∑ x : β, B x := by
  calc
    _ ≤ (∑ s : α, g s * (C * ∑ x : β, H s x)) / D :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hpoint s) (hg s))) hD
    _ = C * ∑ x : β, (∑ s : α, g s * H s x) / D := by
      rw [Finset.mul_sum]
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div]
      apply congrArg (fun t : ℝ => t / D)
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => havg x)) hC

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
