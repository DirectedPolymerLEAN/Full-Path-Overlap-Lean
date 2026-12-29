module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.LocalChains
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.InternalTranslation
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.BlockTranslation
import Mathlib.Tactic

/-! The sum over physical internal marks is the original conditional-pattern
sum on the entire extracted block. Its unused prefix and suffix are retained. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
public section

theorem internal_chain_sum_eq_extracted_block {d M N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) (offset : ℕ) (hblock : offset + M ≤ N)
    (w : ℕ → ℕ → ℝ)
    (hW : ∀ (i j : ℕ) (hij : i < j) (hjN : j ≤ N),
      w i j = simpleWalkTransitionProbability hd (j - i)
        (walkPositionAt hd s j hjN - walkPositionAt hd s i (hij.le.trans hjN)) /
          (walkCollisionGreenFunction hd).toReal)
    (a b : Fin (M + 1)) (hab : a ≤ b) :
    let u : WalkSteps d M := fun k => s ⟨offset + k.val, by omega⟩
    (∑ B ∈ (Finset.Ioo (offset + a.val) (offset + b.val)).powerset,
      if offset + a.val = offset + b.val then 1 else
        finiteChainWeight w (offset + a.val) (insert (offset + b.val) B)) =
      ∑ A : {A : Finset ↥(Finset.Icc (1 : ℕ) M) //
        (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
          max a.val (A.sup (fun k => k.val)) = b.val},
        ∏ k ∈ A.val, simpleWalkTransitionProbability hd
          (k.val - (max a (walkPinningPreviousMarkedTime A.val k)).val)
          (walkPositionAt hd u k.val (Finset.mem_Icc.mp k.property).2 -
            walkPositionAt hd u (max a (walkPinningPreviousMarkedTime A.val k)).val
              (Nat.le_of_lt_succ (max a (walkPinningPreviousMarkedTime A.val k)).isLt)) /
            (walkCollisionGreenFunction hd).toReal := by
  intro u
  rw [internal_chain_sum_add]
  apply internal_chain_sum_eq_source_transition_sum hd u
    (fun i j => w (offset + i) (offset + j)) _ a b hab
  intro i j hij hjM
  have hjN : offset + j ≤ N := (Nat.add_le_add_left hjM offset).trans hblock
  rw [hW (offset + i) (offset + j) (Nat.add_lt_add_left hij offset) hjN,
    Nat.add_sub_add_left,
    walk_displacement_eq_extracted_block hd s offset hblock i j hij.le hjM]

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
