module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.LocalChains
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.InternalTranslation
import Mathlib.Tactic

/-! The physical strict-interior chain sum is the original conditional-pattern
sum with all times shifted by the block start, on the unchanged full walk. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
open LeanPractice.PathOverlap.Internal.ConditionalMean
open LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem internal_chain_sum_eq_shifted_source_sum {d M N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) (offset : ℕ) (hblock : offset + M ≤ N)
    (w : ℕ → ℕ → ℝ)
    (hW : ∀ (i j : ℕ) (hij : i < j) (hjN : j ≤ N),
      w i j = simpleWalkTransitionProbability hd (j - i)
        (walkPositionAt hd s j hjN - walkPositionAt hd s i (hij.le.trans hjN)) /
          (walkCollisionGreenFunction hd).toReal)
    (a b : Fin (M + 1)) (hab : a ≤ b) :
    (∑ B ∈ (Finset.Ioo (offset + a.val) (offset + b.val)).powerset,
      if offset + a.val = offset + b.val then 1 else
        finiteChainWeight w (offset + a.val) (insert (offset + b.val) B)) =
      ∑ A : {A : Finset ↥(Finset.Icc (1 : ℕ) M) //
        (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
          max a.val (A.sup (fun k => k.val)) = b.val},
        ∏ k ∈ A.val, simpleWalkTransitionProbability hd
          ((offset + k.val) - (offset + (max a (walkPinningPreviousMarkedTime A.val k)).val))
          (walkPositionAt hd s (offset + k.val) (by
              have hk := (Finset.mem_Icc.mp k.property).2
              omega) -
            walkPositionAt hd s (offset + (max a (walkPinningPreviousMarkedTime A.val k)).val)
              (by have hp := (max a (walkPinningPreviousMarkedTime A.val k)).isLt; omega)) /
            (walkCollisionGreenFunction hd).toReal := by
  rw [internal_chain_sum_add]
  have hs := sum_internal_patterns_eq_source_patterns a b hab
    (finiteChainWeight (fun i j => w (offset + i) (offset + j)) a.val)
  simp only [finiteChainWeight_empty] at hs
  rw [hs]
  apply Finset.sum_congr rfl
  intro A _
  rw [finiteChainWeight_source_times]
  apply Finset.prod_congr rfl
  intro k hk
  have hprev : (max a (walkPinningPreviousMarkedTime A.val k)).val < k.val :=
    max_lt (A.property.1 k hk).1 (walkPinningPreviousMarkedTime_lt A.val k)
  have hkM := (Finset.mem_Icc.mp k.property).2
  exact hW _ _ (Nat.add_lt_add_left hprev offset) (by omega)

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
