module

public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt

/-! Injective time labels separate every pair of coordinates at different times;
a finite product of meeting factors is a power of the meeting count. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.PolymerMomentComparison
public section

theorem separated_pair_coordinates {I J X : Type*}
    (time : I → J) (ht : Function.Injective time) (f g : I → X) :
    ∀ i j, i ≠ j →
      (time i, f i) ≠ (time j, f j) ∧
      (time i, f i) ≠ (time j, g j) ∧
      (time i, g i) ≠ (time j, f j) ∧
      (time i, g i) ≠ (time j, g j) := by
  intro i j hij
  have hne (x y : X) : (time i, x) ≠ (time j, y) := by
    intro h
    exact hij (ht (congrArg Prod.fst h))
  exact ⟨hne _ _, hne _ _, hne _ _, hne _ _⟩

theorem prod_meeting_factors {I : Type*} (p : I → Prop) [DecidablePred p]
    (a : ℝ) (s : Finset I) :
    (∏ i ∈ s, if p i then a else 1) =
      a ^ (∑ i ∈ s, if p i then 1 else 0) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.prod_cons, Finset.sum_cons, pow_add]
    rw [ih]
    by_cases hp : p i
    · simp only [ite_eq_left hp, pow_one]
    · simp only [ite_eq_right hp, pow_zero, one_mul]

end
end LeanPractice.PathOverlap.Internal.PolymerMomentComparison
