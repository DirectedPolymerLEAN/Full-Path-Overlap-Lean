module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.InternalPatterns
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.LocalPatternAverage
import Mathlib.Tactic

/-! The absolute internal-chain sum and the existing conditional marked-time
sum use exactly the same transitions. The representation premise below only
identifies a supplied weight with the actual increasing-time formula. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
open LeanPractice.PathOverlap.Internal.ConstrainedSummability
open LeanPractice.PathOverlap.Internal.ConditionalMean
public section

theorem source_chain_eq_transition_product {d N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) (w : ℕ → ℕ → ℝ)
    (hW : ∀ (i j : ℕ) (hij : i < j) (hjN : j ≤ N),
      w i j = simpleWalkTransitionProbability hd (j - i)
        (walkPositionAt hd s j hjN - walkPositionAt hd s i (hij.le.trans hjN)) /
          (walkCollisionGreenFunction hd).toReal)
    (a : Fin (N + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) :
    finiteChainWeight w a.val (A.map (Function.Embedding.subtype _)) =
      ∏ k ∈ A, simpleWalkTransitionProbability hd
        (k.val - (max a (walkPinningPreviousMarkedTime A k)).val)
        (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
          walkPositionAt hd s (max a (walkPinningPreviousMarkedTime A k)).val
            (Nat.le_of_lt_succ (max a (walkPinningPreviousMarkedTime A k)).isLt)) /
          (walkCollisionGreenFunction hd).toReal := by
  rw [finiteChainWeight_source_times]
  apply Finset.prod_congr rfl
  intro k hk
  exact hW _ _ (max_lt (hA k hk) (walkPinningPreviousMarkedTime_lt A k))
    (Finset.mem_Icc.mp k.property).2

theorem internal_chain_sum_eq_source_transition_sum {d N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) (w : ℕ → ℕ → ℝ)
    (hW : ∀ (i j : ℕ) (hij : i < j) (hjN : j ≤ N),
      w i j = simpleWalkTransitionProbability hd (j - i)
        (walkPositionAt hd s j hjN - walkPositionAt hd s i (hij.le.trans hjN)) /
          (walkCollisionGreenFunction hd).toReal)
    (a b : Fin (N + 1)) (hab : a ≤ b) :
    (∑ B ∈ (Finset.Ioo a.val b.val).powerset,
      if a.val = b.val then 1 else finiteChainWeight w a.val (insert b.val B)) =
      ∑ A : {A : Finset ↥(Finset.Icc (1 : ℕ) N) //
        (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
          max a.val (A.sup (fun k => k.val)) = b.val},
        ∏ k ∈ A.val, simpleWalkTransitionProbability hd
          (k.val - (max a (walkPinningPreviousMarkedTime A.val k)).val)
          (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
            walkPositionAt hd s (max a (walkPinningPreviousMarkedTime A.val k)).val
              (Nat.le_of_lt_succ (max a (walkPinningPreviousMarkedTime A.val k)).isLt)) /
            (walkCollisionGreenFunction hd).toReal := by
  calc
    _ = ∑ B ∈ (Finset.Ioo a.val b.val).powerset,
        if a.val = b.val then finiteChainWeight w a.val ∅
          else finiteChainWeight w a.val (insert b.val B) := by
      simp only [finiteChainWeight_empty]
    _ = ∑ A : {A : Finset ↥(Finset.Icc (1 : ℕ) N) //
        (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
          max a.val (A.sup (fun k => k.val)) = b.val},
        finiteChainWeight w a.val (A.val.map (Function.Embedding.subtype _)) :=
      sum_internal_patterns_eq_source_patterns a b hab (finiteChainWeight w a.val)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      exact source_chain_eq_transition_product hd s w hW a A.val
        (fun k hk => (A.property.1 k hk).1)

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
