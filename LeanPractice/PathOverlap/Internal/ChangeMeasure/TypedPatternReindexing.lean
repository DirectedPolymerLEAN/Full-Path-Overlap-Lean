module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.TypedPatternTuples
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.CoordinateFilters
import Mathlib.Tactic

/-! Endpoint reindexing for a summand that uses the actual nonempty pattern
proofs. The map back to patterns is completely characterized by insertion. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem exists_pattern_family_reindex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l r : ι → ℕ) (terminal : ι → Prop) [DecidablePred terminal] :
    let S := fun i => (Finset.Icc (l i) (r i)).powerset.filter Finset.Nonempty
    let P := fun i => if terminal i then
      (Finset.Icc (l i) (r i)).image (fun a => (a, r i)) else
      ((Finset.Icc (l i) (r i)) ×ˢ (Finset.Icc (l i) (r i))).filter
        (fun v : ℕ × ℕ => v.1 ≤ v.2)
    ∃ E : (Σ ab : (i : ι) → ↥(P i),
        (i : ι) → ↥((Finset.Ioo (ab i).val.1 (ab i).val.2).powerset)) →
          (i : ι) → ↥(S i),
      (∀ z i, (E z i).val = insert (z.1 i).val.1 (insert (z.1 i).val.2 (z.2 i).val)) ∧
      ∀ F : ((i : ι) → ↥(S i)) → ℝ,
        (∑ A : (i : ι) → ↥(S i),
          if ∀ i, (if terminal i then r i ∈ (A i).val else True) then F A else 0) =
        ∑ ab : (i : ι) → ↥(P i),
          ∑ B : (i : ι) → ↥((Finset.Ioo (ab i).val.1 (ab i).val.2).powerset),
            F (E ⟨ab, B⟩) := by
  intro S P
  let p (i : ι) (A : Finset ℕ) : Prop := if terminal i then r i ∈ A else True
  let T := fun i => (Finset.Icc (l i) (r i)).powerset.filter (fun A => A.Nonempty ∧ p i A)
  let lift (A : (i : ι) → ↥(T i)) (i : ι) : ↥(S i) :=
    ⟨(A i).val, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (A i).property).1,
      (Finset.mem_filter.mp (A i).property).2.1⟩⟩
  obtain ⟨group, hgroup⟩ := exists_typed_pattern_tuple_equiv l r terminal
  let e (i : ι) : {A : ↥(S i) // p i A.val} ≃ ↥(T i) :=
    { toFun := fun A => ⟨A.val.val, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp A.val.property).1,
          (Finset.mem_filter.mp A.val.property).2, A.property⟩⟩
      invFun := fun A =>
        ⟨⟨A.val, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp A.property).1,
          (Finset.mem_filter.mp A.property).2.1⟩⟩, (Finset.mem_filter.mp A.property).2.2⟩
      left_inv := by intro A; rfl
      right_inv := by intro A; rfl }
  refine ⟨fun z => lift (group.symm z), ?_, ?_⟩
  · intro z i
    exact hgroup z i
  · intro F
    calc
      _ = ∑ A : (i : ι) → {A : ↥(S i) // p i A.val}, F (fun i => (A i).val) :=
        sum_pi_subtype_indicator (fun i (A : ↥(S i)) => p i A.val) F
      _ = ∑ A : (i : ι) → ↥(T i), F (lift A) :=
        sum_pi_equiv_coordinates e (fun A => F (fun i => (A i).val))
      _ = ∑ z : Σ ab : (i : ι) → ↥(P i),
          (i : ι) → ↥((Finset.Ioo (ab i).val.1 (ab i).val.2).powerset),
          F (lift (group.symm z)) := (group.symm.sum_comp (fun A => F (lift A))).symm
      _ = _ := Fintype.sum_sigma (fun z => F (lift (group.symm z)))

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
