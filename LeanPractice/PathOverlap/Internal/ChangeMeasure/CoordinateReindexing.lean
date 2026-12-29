module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Basic.Real.Basic

/-! Finite reindexing separates a family of dependent pairs into its first
coordinates and its second coordinates. All summands may be signed. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem sum_pi_equiv_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (e : ∀ i, A i ≃ B i) (F : (∀ i, A i) → ℝ) :
    (∑ x : ∀ i, A i, F x) =
      ∑ y : ∀ i, B i, F (fun i => (e i).symm (y i)) := by
  exact ((Equiv.piCongrRight e).symm.sum_comp F).symm

theorem sum_pi_sigma_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} {B : ∀ i, A i → Type*}
    [∀ i, Fintype (A i)] [∀ i a, Fintype (B i a)]
    (F : (∀ i, Σ a : A i, B i a) → ℝ) :
    (∑ z : ∀ i, Σ a : A i, B i a, F z) =
      ∑ a : ∀ i, A i, ∑ b : ∀ i, B i (a i), F (fun i => ⟨a i, b i⟩) := by
  let e : (∀ i, Σ a : A i, B i a) ≃ (Σ a : ∀ i, A i, ∀ i, B i (a i)) :=
    { toFun := fun z => ⟨fun i => (z i).1, fun i => (z i).2⟩
      invFun := fun z i => ⟨z.1 i, z.2 i⟩
      left_inv := by intro z; rfl
      right_inv := by intro z; cases z; rfl }
  calc
    _ = ∑ z : Σ a : ∀ i, A i, ∀ i, B i (a i), F (e.symm z) :=
      (e.symm.sum_comp F).symm
    _ = _ := Fintype.sum_sigma (fun z => F (e.symm z))

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
