module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Previous exits of a nonempty strictly ordered finite block family

The supremum of all earlier marks is the previous block's maximum. The first
block starts at zero, regardless of its first actual mark. This uses the pinned
Mathlib finite-supremum and extrema API; no probability assumptions are involved.
-/

open scoped Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

public section

/-- On a nonempty finite set of natural numbers, the bottom-based supremum is
its actual maximum. -/
theorem nat_finset_sup_id_eq_max' (A : Finset ℕ) (hA : A.Nonempty) :
    A.sup id = A.max' hA :=
  (Finset.sup'_eq_sup hA id).symm

/-- All earlier nonempty ordered blocks have the same last mark as the
immediately preceding block; there are no earlier marks at index zero. -/
theorem ordered_block_previous_sup {n : ℕ} (A : Fin (n + 1) → Finset ℕ)
    (hA : ∀ j, (A j).Nonempty)
    (horder : ∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y)
    (j : Fin (n + 1)) :
    ((Finset.univ.filter (fun i => i < j)).biUnion A).sup id =
      if j.val = 0 then 0 else
        (A ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩).sup id := by
  by_cases hj : j.val = 0
  · have he : Finset.univ.filter (fun i : Fin (n + 1) => i < j) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i _ hij
      change i.val < j.val at hij
      omega
    rw [he, Finset.biUnion_empty, Finset.sup_empty, ite_eq_left hj]
    rfl
  · rw [ite_eq_right hj]
    let prev : Fin (n + 1) := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    change _ = (A prev).sup id
    have hpj : prev < j := by
      change j.val - 1 < j.val
      omega
    have hprev : prev ∈ Finset.univ.filter (fun i => i < j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj⟩
    apply le_antisymm
    · apply Finset.sup_le
      intro x hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
      have hij : i < j := (Finset.mem_filter.mp hi).2
      by_cases hip : i = prev
      · subst i
        exact Finset.le_sup (f := id) hxi
      · have hval : i.val ≠ prev.val := fun he => hip (Fin.ext he)
        have hip' : i < prev := by
          change i.val < j.val - 1
          change i.val < j.val at hij
          change i.val ≠ j.val - 1 at hval
          omega
        exact (horder i prev hip' x hxi _ ((A prev).max'_mem (hA prev))).le.trans
          (Finset.le_sup (f := id) ((A prev).max'_mem (hA prev)))
    · exact Finset.sup_mono (fun x hx => Finset.mem_biUnion.mpr ⟨prev, hprev, hx⟩)

/-- The previous exit does not exceed the first actual mark of the current
block, including the first block's zero starting point. -/
theorem ordered_block_previous_le_min {n : ℕ} (A : Fin (n + 1) → Finset ℕ)
    (hA : ∀ j, (A j).Nonempty)
    (horder : ∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y)
    (j : Fin (n + 1)) :
    (if j.val = 0 then 0 else
      (A ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩).sup id) ≤
        (A j).min' (hA j) := by
  by_cases hj : j.val = 0
  · rw [ite_eq_left hj]
    exact Nat.zero_le _
  · rw [ite_eq_right hj]
    apply Finset.sup_le
    intro x hx
    apply (horder _ j ?_ x hx _ ((A j).min'_mem (hA j))).le
    change j.val - 1 < j.val
    omega

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
