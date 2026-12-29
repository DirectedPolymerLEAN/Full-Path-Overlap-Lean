module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.PatternEndpointPropositions
public import Mathlib.Logic.Equiv.Basic

/-! Canonical coordinatewise endpoint grouping for membership-dependent
summands. The entire inverse family is characterized by literal insertion. -/
open scoped Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem exists_typed_pattern_tuple_equiv {ι : Type*}
    (l r : ι → ℕ) (terminal : ι → Prop) [DecidablePred terminal] :
    let S := fun i => (Finset.Icc (l i) (r i)).powerset.filter
      (fun A => A.Nonempty ∧ (if terminal i then r i ∈ A else True))
    let P := fun i => if terminal i then
      (Finset.Icc (l i) (r i)).image (fun a => (a, r i)) else
      ((Finset.Icc (l i) (r i)) ×ˢ (Finset.Icc (l i) (r i))).filter
        (fun v : ℕ × ℕ => v.1 ≤ v.2)
    ∃ e : ((i : ι) → ↥(S i)) ≃
        (Σ ab : (i : ι) → ↥(P i),
          (i : ι) → ↥((Finset.Ioo (ab i).val.1 (ab i).val.2).powerset)),
      ∀ z i, ((e.symm z) i).val = insert (z.1 i).val.1 (insert (z.1 i).val.2 (z.2 i).val) := by
  intro S P
  have hex (i : ι) :
      ∃ e : ↥(S i) ≃ (Σ ab : ↥(P i), ↥((Finset.Ioo ab.val.1 ab.val.2).powerset)),
        ∀ z, (e.symm z).val = insert z.1.val.1 (insert z.1.val.2 z.2.val) := by
    obtain ⟨e, _hforward, hinverse⟩ := exists_pattern_endpoint_equiv_prop (l i) (r i) (terminal i)
    exact ⟨e, hinverse⟩
  choose e hi using hex
  let group : ((i : ι) → Σ ab : ↥(P i), ↥((Finset.Ioo ab.val.1 ab.val.2).powerset)) ≃
      (Σ ab : (i : ι) → ↥(P i), (i : ι) → ↥((Finset.Ioo (ab i).val.1 (ab i).val.2).powerset)) :=
    { toFun := fun z => ⟨fun i => (z i).1, fun i => (z i).2⟩
      invFun := fun z i => ⟨z.1 i, z.2 i⟩
      left_inv := by intro z; rfl
      right_inv := by intro z; cases z; rfl }
  refine ⟨(Equiv.piCongrRight e).trans group, ?_⟩
  rintro ⟨ab, B⟩ i
  exact hi i ⟨ab i, B i⟩

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
