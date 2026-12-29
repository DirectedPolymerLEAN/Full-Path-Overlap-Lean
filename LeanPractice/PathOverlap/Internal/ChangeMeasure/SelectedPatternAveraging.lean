module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.BlockTranslation
import LeanPractice.PathOverlap.Internal.ChangeMeasure.SelectedAveraging
import Mathlib.Tactic

/-!
# Selected physical-block averages of the actual marked factors

Only the selected positive block labels carry change weights. The local pattern
uses the full unconditioned L-step walk, including its unused prefix and suffix.
This is the finite averaging step after removal of all crossing factors.
-/

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

public section

/-- Every selected label supplies a complete physical block. -/
theorem block_end_le_of_label_le {m : ℕ} (L j : ℕ+) (hj : j.val ≤ m) :
    (j.val - 1) * L.val + L.val ≤ m * L.val := by
  calc
    _ = ((j.val - 1) + 1) * L.val := by rw [Nat.add_mul, one_mul]
    _ = j.val * L.val :=
      congrArg (fun r : ℕ => r * L.val) (Nat.sub_add_cancel j.pos)
    _ ≤ m * L.val := Nat.mul_le_mul_right L.val hj

/-- The actual selected within-block factors average as their full-block local
counterparts; every omitted physical block contributes exactly one. -/
theorem average_selected_physical_block_pattern_product {d m : ℕ} (hd : 0 < d)
    (L : ℕ+) (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (I : Finset ℕ+) (hI : ∀ j ∈ I, j.val ≤ m)
    (a : I → Fin (L.val + 1))
    (A : I → Finset ↥(Finset.Icc (1 : ℕ) L.val))
    (hA : ∀ j, ∀ k ∈ A j, (a j).val < k.val) :
    let o (j : I) : ℕ := (j.val.val - 1) * L.val
    let H (j : I) (u : WalkSteps d L.val) : ℝ :=
      walkPinningChangeWeight hd L K γ hγ hγ1 u {1}
        (fun r hr => by have he := Finset.mem_singleton.mp hr; subst r; simp) *
        ∏ k ∈ A j,
          simpleWalkTransitionProbability hd
            (k.val - (max (a j) (walkPinningPreviousMarkedTime (A j) k)).val)
            (walkPositionAt hd u k.val (Finset.mem_Icc.mp k.property).2 -
              walkPositionAt hd u (max (a j) (walkPinningPreviousMarkedTime (A j) k)).val
                (Nat.le_of_lt_succ (max (a j) (walkPinningPreviousMarkedTime (A j) k)).isLt)) /
            (walkCollisionGreenFunction hd).toReal
    let G (s : WalkSteps d (m * L.val)) (j : I) : ℝ :=
      walkPinningChangeWeight hd L K γ hγ hγ1 s {j.val}
        (fun r hr => by
          have he := Finset.mem_singleton.mp hr
          subst r
          exact Nat.mul_le_mul_right L.val (hI j.val j.property)) *
        ∏ k ∈ A j,
          simpleWalkTransitionProbability hd
            ((o j + k.val) - (o j + (max (a j) (walkPinningPreviousMarkedTime (A j) k)).val))
            (walkPositionAt hd s (o j + k.val) (by
                have hb : o j + L.val ≤ m * L.val :=
                  block_end_le_of_label_le L j.val (hI j.val j.property)
                have hk := (Finset.mem_Icc.mp k.property).2
                omega) -
              walkPositionAt hd s (o j + (max (a j) (walkPinningPreviousMarkedTime (A j) k)).val)
                (by
                  have hb : o j + L.val ≤ m * L.val :=
                    block_end_le_of_label_le L j.val (hI j.val j.property)
                  have hp := (max (a j) (walkPinningPreviousMarkedTime (A j) k)).isLt
                  omega)) /
            (walkCollisionGreenFunction hd).toReal
    (∑ s : WalkSteps d (m * L.val), ∏ j : I, G s j) /
        (2 * (d : ℝ)) ^ (m * L.val) =
      ∏ j : I, (∑ u : WalkSteps d L.val, H j u) / (2 * (d : ℝ)) ^ L.val := by
  intro o H G
  let e : I → Fin m := fun j => ⟨j.val.val - 1, by
    have hj := j.val.pos
    have hm := hI j.val j.property
    omega⟩
  have hpoint (s : WalkSteps d (m * L.val)) :
      (∏ j : I, G s j) =
        ∏ j : I, H j (fun k => s (finProdFinEquiv (e j, k))) := by
    apply Finset.prod_congr rfl
    intro j _
    have hk : j.val.val * L.val ≤ m * L.val :=
      Nat.mul_le_mul_right L.val (hI j.val j.property)
    have hb : o j + L.val ≤ m * L.val :=
      block_end_le_of_label_le L j.val (hI j.val j.property)
    have hv : (fun k : Fin L.val => s ⟨o j + k.val, by omega⟩) =
        (fun k => s (finProdFinEquiv (e j, k))) := by
      funext k
      apply congrArg s
      apply Fin.ext
      change (j.val.val - 1) * L.val + k.val = k.val + L.val * (j.val.val - 1)
      rw [Nat.mul_comm, Nat.add_comm]
    have hw := change_weight_singleton_eq_first_block hd L K γ hγ hγ1 s j.val hk
    rw [hv] at hw
    have ht := interval_transition_product_eq_extracted_block hd s (o j) hb
      (a j) (A j) (hA j)
    rw [hv] at ht
    exact congrArg₂ (fun x y : ℝ => x * y) hw ht
  calc
    _ = (∑ s : WalkSteps d (m * L.val),
        ∏ j : I, H j (fun k => s (finProdFinEquiv (e j, k)))) /
          (2 * (d : ℝ)) ^ (m * L.val) :=
      congrArg (fun t : ℝ => t / (2 * (d : ℝ)) ^ (m * L.val))
        (Finset.sum_congr rfl (fun s _ => hpoint s))
    _ = _ := average_selected_physical_block_functions hd L I hI H

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
