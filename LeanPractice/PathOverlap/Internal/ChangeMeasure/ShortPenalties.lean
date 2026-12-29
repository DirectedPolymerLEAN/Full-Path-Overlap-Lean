module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.CoordinateIteration
import Mathlib.Tactic

/-! Algebraic conversion of each short-span comparison into a removable
penalty. Actual incoming and outgoing factors stay in the weight throughout. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

/-- The full weighted sum plus its short part is controlled using the same
full sum. This identity also retains short spans of duration zero. -/
theorem weighted_short_penalty_le {α : Type*} [Fintype α]
    (w : α → ℝ) (P : α → Prop) [DecidablePred P] (δ ρ : ℝ)
    (hshort : (∑ a : α, if P a then w a else 0) ≤ ρ * ∑ a : α, w a) :
    (∑ a : α, w a * (δ + if P a then 1 else 0)) ≤
      (δ + ρ) * ∑ a : α, w a := by
  have heq : (∑ a : α, w a * (δ + if P a then 1 else 0)) =
      δ * (∑ a : α, w a) + ∑ a : α, if P a then w a else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> ring
  rw [heq, add_mul]
  exact add_le_add le_rfl hshort

/-- Uniform slice comparisons remove every finite block penalty. This is
conditional finite algebra; actual renewal slice estimates are separate inputs. -/
theorem finite_coordinate_short_penalty_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ i, Fintype (α i)]
    (W : (∀ j, α j) → ℝ) (P : ∀ i, α i → Prop)
    [∀ i, DecidablePred (P i)] (δ ρ : ℝ) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hshort : ∀ (i : ι) (y : ∀ j : {j // j ≠ i}, α j.val),
      (∑ a : α i, if P i a then W ((Equiv.piSplitAt i α).symm (a, y)) else 0) ≤
        ρ * ∑ a : α i, W ((Equiv.piSplitAt i α).symm (a, y))) :
    (∑ x : ∀ j, α j, W x * ∏ i, (δ + if P i (x i) then 1 else 0)) ≤
      (δ + ρ) ^ Fintype.card ι * ∑ x : ∀ j, α j, W x := by
  apply finite_coordinate_penalty_bound α W
    (fun i a => δ + if P i a then 1 else 0) (δ + ρ) (add_nonneg hδ hρ)
  · intro i a
    split_ifs
    · exact add_nonneg hδ zero_le_one
    · simpa only [add_zero] using hδ
  · intro i y
    exact weighted_short_penalty_le _ (P i) δ ρ (hshort i y)

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
