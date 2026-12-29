module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.InternalPatterns
public import LeanPractice.PathOverlap.Internal.ConditionalMean.PatternWeights
import Mathlib.Tactic

/-! Summing every strict internal pattern gives the existing positive-gap
renewal mass. The function K is arbitrary and need not be nonnegative. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
open LeanPractice.PathOverlap.Internal.ConstrainedSummability
open LeanPractice.PathOverlap.Internal.ConditionalMean
public section

theorem positive_gap_kernel_index (K : ℕ → ℝ) :
    (fun (_ : ℕ) (g : ℕ+) => K ((g.val - 1) + 1)) =
      (fun (_ : ℕ) (g : ℕ+) => K g.val) := by
  funext _i g
  congr 1
  have hg := g.pos
  omega

theorem internal_gap_chain_sum_eq_mass (K : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ B ∈ (Finset.Ioo a b).powerset,
      if a = b then 1 else finiteChainWeight (fun i j => K (j - i)) a (insert b B)) =
      DirectedPolymer.renewalMassFunction (fun _ g => K g.val)
        0 (b - a) (Nat.zero_le _) := by
  let af : Fin (b + 1) := ⟨a, by omega⟩
  let bf : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
  have habf : af ≤ bf := hab
  have hs := sum_internal_patterns_eq_source_patterns af bf habf
    (finiteChainWeight (fun i j => K (j - i)) a)
  simp only [finiteChainWeight_empty] at hs
  rw [hs]
  calc
    _ = ∑ A : {A : Finset ↥(Finset.Icc (1 : ℕ) b) //
        (∀ k ∈ A, a < k.val ∧ k.val ≤ b) ∧
          max a (A.sup (fun k => k.val)) = b},
        ∏ k ∈ A.val, K ((k.val - max a (walkPinningPreviousMarkedTime A.val k).val - 1) + 1) := by
      apply Finset.sum_congr rfl
      intro A _
      rw [finiteChainWeight_source_times]
      apply Finset.prod_congr rfl
      intro k hk
      have hgap := conditional_gap_pos af A.val (fun j hj => (A.property.1 j hj).1) k hk
      have he : (k.val - max a (walkPinningPreviousMarkedTime A.val k).val - 1) + 1 =
          k.val - max a (walkPinningPreviousMarkedTime A.val k).val := by
        change 0 < k.val - max a (walkPinningPreviousMarkedTime A.val k).val at hgap
        omega
      rw [he]
    _ = _ := by
      have hmass := source_pattern_normalizer_eq_mass (fun t => K (t + 1)) af bf habf
      simpa only [positive_gap_kernel_index] using hmass

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
