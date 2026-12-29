module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.BlockTranslation

/-!
# Full-path averages of actual physical-block pattern factors

The averaging theorem is moved mechanically from version 1 of BlockTranslation.
Its exact statement and proof are unchanged; the four translation lemmas remain
in BlockTranslation and are re-exported by this module.
-/

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

public section

/-- Full-path averaging of the actual within-block change weights and marked
transition products is the product of their unconditioned full-block averages. -/
theorem average_physical_block_pattern_product {d m : ℕ} (hd : 0 < d)
    (L : ℕ+) (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (a : Fin m → Fin ((L : ℕ) + 1))
    (A : Fin m → Finset ↥(Finset.Icc (1 : ℕ) (L : ℕ)))
    (hA : ∀ i, ∀ k ∈ A i, (a i).val < k.val) :
    (∑ s : WalkSteps d (m * (L : ℕ)), ∏ i : Fin m,
      walkPinningChangeWeight hd L K γ hγ hγ1 s {⟨i.val + 1, Nat.succ_pos _⟩}
        (fun j hj => by
          have he := Finset.mem_singleton.mp hj
          subst j
          exact Nat.mul_le_mul_right (L : ℕ) i.isLt) *
        ∏ k ∈ A i,
          simpleWalkTransitionProbability hd
            ((i.val * (L : ℕ) + k.val) -
              (i.val * (L : ℕ) + (max (a i) (walkPinningPreviousMarkedTime (A i) k)).val))
            (walkPositionAt hd s (i.val * (L : ℕ) + k.val) (by
                have hk := (Finset.mem_Icc.mp k.property).2
                have hi := Nat.mul_le_mul_right (L : ℕ) i.isLt
                rw [Nat.succ_mul] at hi
                omega) -
              walkPositionAt hd s
                (i.val * (L : ℕ) + (max (a i) (walkPinningPreviousMarkedTime (A i) k)).val)
                (by
                  have hp := (max (a i) (walkPinningPreviousMarkedTime (A i) k)).isLt
                  have hi := Nat.mul_le_mul_right (L : ℕ) i.isLt
                  rw [Nat.succ_mul] at hi
                  omega)) /
            (walkCollisionGreenFunction hd).toReal) / (2 * (d : ℝ)) ^ (m * (L : ℕ)) =
      ∏ i : Fin m, (∑ u : WalkSteps d (L : ℕ),
        walkPinningChangeWeight hd L K γ hγ hγ1 u {1}
          (fun j hj => by have he := Finset.mem_singleton.mp hj; subst j; simp) *
          ∏ k ∈ A i,
            simpleWalkTransitionProbability hd
              (k.val - (max (a i) (walkPinningPreviousMarkedTime (A i) k)).val)
              (walkPositionAt hd u k.val (Finset.mem_Icc.mp k.property).2 -
                walkPositionAt hd u (max (a i) (walkPinningPreviousMarkedTime (A i) k)).val
                  (Nat.le_of_lt_succ
                    (max (a i) (walkPinningPreviousMarkedTime (A i) k)).isLt)) /
              (walkCollisionGreenFunction hd).toReal) / (2 * (d : ℝ)) ^ (L : ℕ) := by
  let H (i : Fin m) (u : WalkSteps d (L : ℕ)) : ℝ :=
    walkPinningChangeWeight hd L K γ hγ hγ1 u {1}
      (fun j hj => by have he := Finset.mem_singleton.mp hj; subst j; simp) *
      ∏ k ∈ A i,
        simpleWalkTransitionProbability hd
          (k.val - (max (a i) (walkPinningPreviousMarkedTime (A i) k)).val)
          (walkPositionAt hd u k.val (Finset.mem_Icc.mp k.property).2 -
            walkPositionAt hd u (max (a i) (walkPinningPreviousMarkedTime (A i) k)).val
              (Nat.le_of_lt_succ (max (a i) (walkPinningPreviousMarkedTime (A i) k)).isLt)) /
          (walkCollisionGreenFunction hd).toReal
  have hpoint (s : WalkSteps d (m * (L : ℕ))) :
      (∏ i : Fin m,
        walkPinningChangeWeight hd L K γ hγ hγ1 s {⟨i.val + 1, Nat.succ_pos _⟩}
          (fun j hj => by
            have he := Finset.mem_singleton.mp hj
            subst j
            exact Nat.mul_le_mul_right (L : ℕ) i.isLt) *
          ∏ k ∈ A i,
            simpleWalkTransitionProbability hd
              ((i.val * (L : ℕ) + k.val) -
                (i.val * (L : ℕ) + (max (a i) (walkPinningPreviousMarkedTime (A i) k)).val))
              (walkPositionAt hd s (i.val * (L : ℕ) + k.val) (by
                  have hk := (Finset.mem_Icc.mp k.property).2
                  have hi := Nat.mul_le_mul_right (L : ℕ) i.isLt
                  rw [Nat.succ_mul] at hi
                  omega) -
                walkPositionAt hd s
                  (i.val * (L : ℕ) + (max (a i) (walkPinningPreviousMarkedTime (A i) k)).val)
                  (by
                    have hp := (max (a i) (walkPinningPreviousMarkedTime (A i) k)).isLt
                    have hi := Nat.mul_le_mul_right (L : ℕ) i.isLt
                    rw [Nat.succ_mul] at hi
                    omega)) /
              (walkCollisionGreenFunction hd).toReal) =
        ∏ i : Fin m, H i (fun j => s (finProdFinEquiv (i, j))) := by
    apply Finset.prod_congr rfl
    intro i _
    have hb : i.val * (L : ℕ) + (L : ℕ) ≤ m * (L : ℕ) := by
      have hi := Nat.mul_le_mul_right (L : ℕ) i.isLt
      rwa [Nat.succ_mul] at hi
    have hv : (fun j : Fin (L : ℕ) => s ⟨i.val * (L : ℕ) + j.val, by omega⟩) =
        (fun j => s (finProdFinEquiv (i, j))) := by
      funext j
      apply congrArg s
      apply Fin.ext
      change i.val * (L : ℕ) + j.val = j.val + (L : ℕ) * i.val
      rw [Nat.mul_comm, Nat.add_comm]
    let k : ℕ+ := ⟨i.val + 1, Nat.succ_pos _⟩
    have hk : (k : ℕ) * (L : ℕ) ≤ m * (L : ℕ) :=
      Nat.mul_le_mul_right (L : ℕ) i.isLt
    have hwblock :
        (fun j : Fin (L : ℕ) => s ⟨((k : ℕ) - 1) * (L : ℕ) + j.val,
          step_index_in_complete_block L k hk j⟩) =
          (fun j => s (finProdFinEquiv (i, j))) := by
      funext j
      apply congrArg s
      apply Fin.ext
      change (i.val + 1 - 1) * (L : ℕ) + j.val = j.val + (L : ℕ) * i.val
      rw [Nat.add_sub_cancel, Nat.mul_comm, Nat.add_comm]
    have hw := change_weight_singleton_eq_first_block hd L K γ hγ hγ1 s k hk
    rw [hwblock] at hw
    have ht := interval_transition_product_eq_extracted_block hd s (i.val * (L : ℕ)) hb
      (a i) (A i) (hA i)
    rw [hv] at ht
    exact congrArg₂ (fun x y : ℝ => x * y) hw ht
  calc
    _ = (∑ s : WalkSteps d (m * (L : ℕ)), ∏ i : Fin m,
        H i (fun j => s (finProdFinEquiv (i, j)))) / (2 * (d : ℝ)) ^ (m * (L : ℕ)) :=
      congrArg (fun t : ℝ => t / (2 * (d : ℝ)) ^ (m * (L : ℕ)))
        (Finset.sum_congr rfl (fun s _ => hpoint s))
    _ = _ := average_walk_block_product hd H

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
