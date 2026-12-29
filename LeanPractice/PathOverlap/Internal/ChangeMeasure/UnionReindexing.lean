module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.PhysicalFamilyReindexing
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.CoordinateReindexing

/-! Reindexing finite pattern families with explicitly equal coordinate
carriers preserves any signed function of their complete marked union. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem sum_pattern_unions_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (S : ι → Finset (Finset ℕ))
    (T : κ → Finset (Finset ℕ)) (e : κ ≃ ι) (hST : ∀ j, S (e j) = T j)
    (F : Finset ℕ → ℝ) :
    (∑ A : (i : ι) → ↥(S i), F (Finset.univ.biUnion (fun i => (A i).val))) =
      ∑ A : (j : κ) → ↥(T j), F (Finset.univ.biUnion (fun j => (A j).val)) := by
  let E (j : κ) : ↥(S (e j)) ≃ ↥(T j) :=
    { toFun := fun A => ⟨A.val, by rw [← hST j]; exact A.property⟩
      invFun := fun A => ⟨A.val, by rw [hST j]; exact A.property⟩
      left_inv := by intro A; rfl
      right_inv := by intro A; rfl }
  calc
    _ = ∑ B : (j : κ) → ↥(S (e j)),
        F (Finset.univ.biUnion (fun i => (B (e.symm i)).val)) :=
      sum_pattern_families_reindex S e (fun A => F (Finset.univ.biUnion A))
    _ = ∑ B : (j : κ) → ↥(S (e j)), F (Finset.univ.biUnion (fun j => (B j).val)) := by
      apply Finset.sum_congr rfl
      intro B _
      rw [← biUnion_equiv_reindex e.symm (fun j => (B j).val)]
    _ = _ := sum_pi_equiv_coordinates E
      (fun A => F (Finset.univ.biUnion (fun j => (A j).val)))

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
