module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.PhysicalBlockEnumeration
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Exact relabelling of finite physical pattern families

The family equivalence is Mathlib's piCongrLeft. These identities preserve all
raw finite sets, their union and terminal indicator, and arbitrary signed real
summands and factors. No probability law or new model definition is introduced.
-/

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

public section

/-- The forward canonical family reindexing is literal composition. -/
theorem pattern_reindex_apply {ι κ : Type*} (S : ι → Finset (Finset ℕ))
    (e : κ ≃ ι) (A : (i : ι) → ↥(S i)) (j : κ) :
    (((Equiv.piCongrLeft (fun i => ↥(S i)) e).symm A) j).val = (A (e j)).val := by
  rw [Equiv.piCongrLeft_symm_apply]

/-- The inverse canonical family reindexing retains the raw finite sets. -/
theorem pattern_reindex_symm_apply {ι κ : Type*} (S : ι → Finset (Finset ℕ))
    (e : κ ≃ ι) (B : (j : κ) → ↥(S (e j))) (i : ι) :
    ((Equiv.piCongrLeft (fun i => ↥(S i)) e B) i).val = (B (e.symm i)).val := by
  rw [Equiv.piCongrLeft_apply]
  have hcast {a b : ι} (h : a = b) (x : ↥(S a)) :
      ((h ▸ x) : ↥(S b)).val = x.val := by
    cases h
    rfl
  exact hcast (e.apply_symm_apply i) (B (e.symm i))

/-- A bijective change of labels leaves the complete marked union unchanged. -/
theorem biUnion_equiv_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (A : ι → Finset ℕ) :
    Finset.univ.biUnion A = Finset.univ.biUnion (fun j => A (e j)) := by
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e.symm i, by simpa only [e.apply_symm_apply] using hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨e j, hj⟩

/-- Arbitrary signed per-block factors are preserved by the same relabelling. -/
theorem product_pattern_family_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (A : ι → Finset ℕ) (H : ι → Finset ℕ → ℝ) :
    (∏ i, H i (A i)) = ∏ j, H (e j) (A (e j)) :=
  (e.prod_comp (fun i => H i (A i))).symm

/-- Sum over the exact dependent pattern carriers with the canonical inverse
composition, without sign or admissibility estimates. -/
theorem sum_pattern_families_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (S : ι → Finset (Finset ℕ)) (e : κ ≃ ι) (F : (ι → Finset ℕ) → ℝ) :
    (∑ A : (i : ι) → ↥(S i), F (fun i => (A i).val)) =
      ∑ B : (j : κ) → ↥(S (e j)), F (fun i => (B (e.symm i)).val) := by
  let E := Equiv.piCongrLeft (fun i => ↥(S i)) e
  rw [← E.sum_comp (fun A => F (fun i => (A i).val))]
  apply Finset.sum_congr rfl
  intro B _
  apply congrArg F
  funext i
  exact pattern_reindex_symm_apply S e B i

/-- The full marked union and its terminal indicator use the same family
bijection; its cardinal exponent is transported without an extra assumption. -/
theorem sum_terminal_pattern_families_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (S : ι → Finset (Finset ℕ)) (e : κ ≃ ι) (N : ℕ) (c : ℝ)
    (F : (ι → Finset ℕ) → ℝ) :
    c ^ Fintype.card ι *
      (∑ A : (i : ι) → ↥(S i),
        if N ∈ Finset.univ.biUnion (fun i => (A i).val) then F (fun i => (A i).val) else 0) =
      c ^ Fintype.card κ *
        ∑ B : (j : κ) → ↥(S (e j)),
          if N ∈ Finset.univ.biUnion (fun j => (B j).val) then
            F (fun i => (B (e.symm i)).val) else 0 := by
  have hc : Fintype.card ι = Fintype.card κ := (Fintype.card_congr e).symm
  rw [hc, sum_pattern_families_reindex S e
    (fun A => if N ∈ Finset.univ.biUnion A then F A else 0)]
  apply congrArg (fun t : ℝ => c ^ Fintype.card κ * t)
  apply Finset.sum_congr rfl
  intro B _
  rw [← biUnion_equiv_reindex e.symm (fun j => (B j).val)]

/-- Actual nonempty subsets of the physical blocks ((j-1)L,jL] retain the
terminal mark at mL and the exponent counting visited blocks under enumeration. -/
theorem physical_pattern_sum_reindex {n : ℕ} (I : Finset ℕ+) (m L : ℕ+)
    (e : Fin (n + 1) ≃ ↥I) (c : ℝ) (F : (↥I → Finset ℕ) → ℝ) :
    let S := fun j : ↥I =>
      (Finset.Icc ((j.val.val - 1) * L.val + 1) (j.val.val * L.val)).powerset.filter
        Finset.Nonempty
    c ^ I.card *
      (∑ A : (j : ↥I) → ↥(S j),
        if m.val * L.val ∈ Finset.univ.biUnion (fun j => (A j).val) then
          F (fun j => (A j).val) else 0) =
      c ^ (n + 1) *
        ∑ B : (j : Fin (n + 1)) → ↥(S (e j)),
          if m.val * L.val ∈ Finset.univ.biUnion (fun j => (B j).val) then
            F (fun j => (B (e.symm j)).val) else 0 := by
  intro S
  have hc : I.card = n + 1 := by
    have h := Fintype.card_congr e
    simpa only [Fintype.card_coe, Fintype.card_fin] using h.symm
  rw [hc]
  apply congrArg (fun t : ℝ => c ^ (n + 1) * t)
  rw [sum_pattern_families_reindex S e
    (fun A => if m.val * L.val ∈ Finset.univ.biUnion A then F A else 0)]
  apply Finset.sum_congr rfl
  intro B _
  rw [← biUnion_equiv_reindex e.symm (fun j => (B j).val)]

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
