module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.CoordinateReindexing
import Mathlib.Tactic

/-! Restricting finite coordinates by literal predicates is equivalent to
retaining their joint indicator inside the original full sum. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem sum_pi_subtype_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (p : ∀ i, A i → Prop) [∀ i, DecidablePred (p i)] (F : (∀ i, A i) → ℝ) :
    (∑ x : ∀ i, A i, if ∀ i, p i (x i) then F x else 0) =
      ∑ x : ∀ i, {a : A i // p i a}, F (fun i => (x i).val) := by
  let T := (Finset.univ : Finset (∀ i, A i)).filter (fun x => ∀ i, p i (x i))
  calc
    _ = ∑ x ∈ T, F x := (Finset.sum_filter _ _).symm
    _ = ∑ x : {x : ∀ i, A i // ∀ i, p i (x i)}, F x.val :=
      Finset.sum_subtype T (fun x => by simp only [T, Finset.mem_filter,
        Finset.mem_univ, true_and]) F
    _ = _ := Fintype.sum_equiv Equiv.subtypePiEquivPi _ _ (fun _ => rfl)

theorem sum_pi_filtered_coordinates {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset α) (p : ι → α → Prop) [∀ i, DecidablePred (p i)]
    (F : (ι → α) → ℝ) :
    (∑ x : (i : ι) → ↥(S i),
      if ∀ i, p i (x i).val then F (fun i => (x i).val) else 0) =
      ∑ x : (i : ι) → ↥((S i).filter (p i)), F (fun i => (x i).val) := by
  rw [sum_pi_subtype_indicator (fun i (a : ↥(S i)) => p i a.val)]
  let e (i : ι) : {a : ↥(S i) // p i a.val} ≃ ↥((S i).filter (p i)) :=
    { toFun := fun a => ⟨a.val.val, Finset.mem_filter.mpr ⟨a.val.property, a.property⟩⟩
      invFun := fun a => ⟨⟨a.val, (Finset.mem_filter.mp a.property).1⟩,
        (Finset.mem_filter.mp a.property).2⟩
      left_inv := by intro a; rfl
      right_inv := by intro a; rfl }
  exact sum_pi_equiv_coordinates e (fun x => F (fun i => (x i).val.val))

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
