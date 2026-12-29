module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingChains
import Mathlib.Tactic

/-! An ordered disjoint family of marked blocks factors into local chains.
The initial point of each local chain is the last mark in all earlier blocks. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
open LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem finiteChainWeight_ordered_blocks {ι : Type*} [LinearOrder ι]
    (w : ℕ → ℕ → ℝ) (p : ℕ) (I : Finset ι) (A : ι → Finset ℕ)
    (horder : ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y) :
    finiteChainWeight w p (I.biUnion A) =
      ∏ j ∈ I, finiteChainWeight w
        (max p (((I.filter (fun i => i < j)).biUnion A).sup id)) (A j) := by
  induction I using Finset.induction_on_max with
  | empty => simp only [Finset.biUnion_empty, finiteChainWeight_empty, Finset.prod_empty]
  | @insert a I hmax ih =>
    have ha : a ∉ I := fun h => (lt_irrefl a) (hmax a h)
    have horderI : ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y := by
      intro i hi j hj hij x hx y hy
      exact horder i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij x hx y hy
    have hcross : ∀ x ∈ I.biUnion A, ∀ y ∈ A a, x < y := by
      intro x hx y hy
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
      exact horder i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self _ _)
        (hmax i hi) x hxi y hy
    have hfiltera : (insert a I).filter (fun i => i < a) = I := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hi, hlt⟩
        · exact False.elim (lt_irrefl _ hlt)
        · exact hi
      · intro hi
        exact ⟨Or.inr hi, hmax i hi⟩
    have hfilter (j : ι) (hj : j ∈ I) :
        (insert a I).filter (fun i => i < j) = I.filter (fun i => i < j) := by
      rw [Finset.filter_insert]
      exact ite_eq_right (not_lt.mpr (hmax j hj).le)
    rw [Finset.biUnion_insert, Finset.union_comm (A a),
      finiteChainWeight_union w p _ _ hcross, ih horderI,
      Finset.prod_insert ha, hfiltera]
    have hrest : (∏ j ∈ I, finiteChainWeight w
        (max p (Finset.sup (((insert a I).filter (fun i => i < j)).biUnion A) id)) (A j)) =
        ∏ j ∈ I, finiteChainWeight w
          (max p (((I.filter (fun i => i < j)).biUnion A).sup id)) (A j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [hfilter j hj]
    rw [hrest, mul_comm]

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
