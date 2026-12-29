module

public import LeanPractice.PathOverlap.WalkPinningChangeWeight
import LeanPractice.PathOverlap.Internal.PathConcatenation

/-!
# Translation to a physical block of walk increments

The segment proof is adapted from this project's
`Internal.ConstrainedSummability.StraddlingWalk.walkPositionAt_segment`.
That source is read only and is not imported here. Its finite concatenation
argument is reproduced using the older completed PathConcatenation interface.

The remaining equalities translate the actual within-block factors underlying
Berger–Toninelli (2010), (43), (45) and (47), retaining the full extracted block.
-/

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

public section

/-- Position in the extracted block is the physical position relative to its start. -/
theorem walkPositionAt_extracted_block {d M N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) (offset : ℕ) (hblock : offset + M ≤ N)
    (a : ℕ) (ha : a ≤ M) :
    walkPositionAt hd (fun j : Fin M => s ⟨offset + j.val, by omega⟩) a ha =
      walkPositionAt hd s (offset + a) (by omega) -
        walkPositionAt hd s offset (by omega) := by
  let u : WalkSteps d (offset + M) := fun j => s (Fin.castLE hblock j)
  let v : WalkSteps d offset := fun j => s ⟨j.val, by omega⟩
  let t : WalkSteps d M := fun j => s ⟨offset + j.val, by omega⟩
  have hu : u = Fin.append v t := by
    funext j
    refine Fin.addCases (fun l => ?_) (fun r => ?_) j
    · rw [Fin.append_left]
      rfl
    · rw [Fin.append_right]
      rfl
  have hright := walkPositionAt_append_right hd v t a ha
  have hleft := walkPositionAt_append_left hd v t offset le_rfl
  rw [← hu] at hright hleft
  change walkPositionAt hd (fun j => s (Fin.castLE hblock j)) (offset + a) _ =
    walkPositionAt hd v offset le_rfl + walkPositionAt hd t a ha at hright
  rw [walkPositionAt_prefix hd hblock s (offset + a) (by omega)] at hright
  change walkPositionAt hd (fun j => s (Fin.castLE hblock j)) offset _ =
    walkPositionAt hd v offset le_rfl at hleft
  rw [walkPositionAt_prefix hd hblock s offset (by omega)] at hleft
  rw [← hleft] at hright
  apply (eq_sub_iff_add_eq).mpr
  rw [add_comm]
  exact hright.symm

/-- Displacements between two physical times in a block use only its increments. -/
theorem walk_displacement_eq_extracted_block {d M N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) (offset : ℕ) (hblock : offset + M ≤ N)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ M) :
    walkPositionAt hd s (offset + b) (by omega) -
        walkPositionAt hd s (offset + a) (by omega) =
      walkPositionAt hd (fun j : Fin M => s ⟨offset + j.val, by omega⟩) b hb -
        walkPositionAt hd (fun j : Fin M => s ⟨offset + j.val, by omega⟩) a
          (hab.trans hb) := by
  rw [walkPositionAt_extracted_block hd s offset hblock b hb,
    walkPositionAt_extracted_block hd s offset hblock a (hab.trans hb)]
  abel

/-- Translating the actual fixed-mark transition product keeps each relative gap
and Green-function factor, including the empty pattern. -/
theorem interval_transition_product_eq_extracted_block {d M N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) (offset : ℕ) (hblock : offset + M ≤ N)
    (a : Fin (M + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) M))
    (hA : ∀ k ∈ A, a.val < k.val) :
    (∏ k ∈ A,
      simpleWalkTransitionProbability hd
        ((offset + k.val) - (offset + (max a (walkPinningPreviousMarkedTime A k)).val))
        (walkPositionAt hd s (offset + k.val) (by
            have hk := (Finset.mem_Icc.mp k.property).2
            omega) -
          walkPositionAt hd s (offset + (max a (walkPinningPreviousMarkedTime A k)).val)
            (by have hp := (max a (walkPinningPreviousMarkedTime A k)).isLt; omega)) /
        (walkCollisionGreenFunction hd).toReal) =
      ∏ k ∈ A,
        simpleWalkTransitionProbability hd
          (k.val - (max a (walkPinningPreviousMarkedTime A k)).val)
          (walkPositionAt hd (fun j : Fin M => s ⟨offset + j.val, by omega⟩) k.val
              (Finset.mem_Icc.mp k.property).2 -
            walkPositionAt hd (fun j : Fin M => s ⟨offset + j.val, by omega⟩)
              (max a (walkPinningPreviousMarkedTime A k)).val
              (Nat.le_of_lt_succ (max a (walkPinningPreviousMarkedTime A k)).isLt)) /
          (walkCollisionGreenFunction hd).toReal := by
  apply Finset.prod_congr rfl
  intro k hk
  have hp : (max a (walkPinningPreviousMarkedTime A k)).val ≤ k.val := by
    change max a.val (walkPinningPreviousMarkedTime A k).val ≤ k.val
    exact (max_lt (hA k hk) (walkPinningPreviousMarkedTime_lt A k)).le
  rw [Nat.add_sub_add_left,
    walk_displacement_eq_extracted_block hd s offset hblock _ k.val hp
      (Finset.mem_Icc.mp k.property).2]

/-- A singleton physical-block change weight is the same first-block weight on
its extracted increments, with the original common epsilon. -/
theorem change_weight_singleton_eq_first_block {d N : ℕ} (hd : 0 < d)
    (L : ℕ+) (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (s : WalkSteps d N) (k : ℕ+) (hk : (k : ℕ) * (L : ℕ) ≤ N) :
    walkPinningChangeWeight hd L K γ hγ hγ1 s {k}
      (fun j hj => by have he := Finset.mem_singleton.mp hj; subst j; exact hk) =
      walkPinningChangeWeight hd L K γ hγ hγ1
        (fun i : Fin (L : ℕ) => s ⟨((k : ℕ) - 1) * (L : ℕ) + i.val,
          step_index_in_complete_block L k hk i⟩) {1}
        (fun j hj => by have he := Finset.mem_singleton.mp hj; subst j; simp) := by
  simp only [walkPinningChangeWeight, Fintype.prod_unique]
  change (if K < walkPinningBlockQuadraticForm hd L s k hk then
      walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1) =
    if K < walkPinningBlockQuadraticForm hd L
      (fun i : Fin (L : ℕ) => s ⟨((k : ℕ) - 1) * (L : ℕ) + i.val,
        step_index_in_complete_block L k hk i⟩) 1 (by simp) then
      walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1
  rw [walkPinningBlockQuadraticForm_eq_first_block hd L s k hk]

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
