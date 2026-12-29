module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Finite coordinate summation for the endpoint-pair comparison. The fiber
contains every other endpoint pair; no factorization of the weight is assumed. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

/-- Split one coordinate from a finite product, summing it first. -/
theorem sum_pi_split_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ i, Fintype (α i)] (i : ι) (f : (∀ j, α j) → ℝ) :
    (∑ x : ∀ j, α j, f x) =
      ∑ y : ∀ j : {j // j ≠ i}, α j.val,
        ∑ a : α i, f ((Equiv.piSplitAt i α).symm (a, y)) := by
  rw [← (Equiv.piSplitAt i α).symm.sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]

/-- A product on coordinates other than i is constant on each i-fiber. -/
theorem prod_other_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) (p : ∀ i, α i → ℝ) (i : ι) (S : Finset ι)
    (hi : i ∉ S) (a : α i) (y : ∀ j : {j // j ≠ i}, α j.val) :
    (∏ j ∈ S, p j (((Equiv.piSplitAt i α).symm (a, y)) j)) =
      ∏ j ∈ S.attach, p j.val (y ⟨j.val, by
        intro h
        exact hi (h ▸ j.property)⟩) := by
  calc
    _ = ∏ j ∈ S.attach,
        p j.val (((Equiv.piSplitAt i α).symm (a, y)) j.val) :=
      (Finset.prod_attach S _).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      have hji : j.val ≠ i := by intro h; exact hi (h ▸ j.property)
      simp only [Equiv.piSplitAt_symm_apply, dite_eq_right hji]

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
