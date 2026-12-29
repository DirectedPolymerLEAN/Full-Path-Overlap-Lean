module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.PatternTranslation
public import LeanPractice.PathOverlap.Internal.ConditionalMean.PatternRecurrence
public import LeanPractice.PathOverlap.Internal.RenewalComparison.FiniteChains
public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingCut
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalKernel
import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingShift
import LeanPractice.PathOverlap.WalkPinningConditionalLaws

/-! Exact weights of the old conditional pattern law. Every used gap is
strictly positive; q n is always evaluated as the weight of gap n+1. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
open LeanPractice.PathOverlap.Internal.RenewalComparison
open LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem finiteChainWeight_source_times {N : ℕ} (w : ℕ → ℕ → ℝ) (a : ℕ)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    finiteChainWeight w a (A.map (Function.Embedding.subtype _)) =
      ∏ k ∈ A, w (max a (walkPinningPreviousMarkedTime A k).val) k.val := by
  unfold finiteChainWeight
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro k _
  rw [Finset.filter_map, Finset.sup_map]
  rfl

theorem conditional_gap_pos {N : ℕ} (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (k : ↥(Finset.Icc (1 : ℕ) N)) (hk : k ∈ A) :
    0 < k.val - max a.val (walkPinningPreviousMarkedTime A k).val := by
  exact Nat.sub_pos_of_lt (max_lt (hA k hk) (walkPinningPreviousMarkedTime_lt A k))

theorem source_weight_eq_chain {N : ℕ} (q : ℕ → ℝ) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (_hA : ∀ k ∈ A, a.val < k.val) :
    (∏ k ∈ A, q (k.val - max a.val (walkPinningPreviousMarkedTime A k).val - 1)) =
      finiteChainWeight (fun i j => q (j - i - 1)) a.val
        (A.map (Function.Embedding.subtype _)) := by
  rw [finiteChainWeight_source_times]

theorem actual_weight_eq_coefficients {d N : ℕ} (hd : 0 < d)
    (a : Fin (N + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) :
    (∏ k ∈ A, walkCollisionProbability hd
        (k.val - max a.val (walkPinningPreviousMarkedTime A k).val) /
          (walkCollisionGreenFunction hd).toReal) =
      ∏ k ∈ A, (fun n => walkCollisionProbability hd (n + 1) /
        (walkCollisionGreenFunction hd).toReal)
          (k.val - max a.val (walkPinningPreviousMarkedTime A k).val - 1) := by
  apply Finset.prod_congr rfl
  intro k hk
  have hgap := conditional_gap_pos a A hA k hk
  have he : (k.val - max a.val (walkPinningPreviousMarkedTime A k).val - 1) + 1 =
      k.val - max a.val (walkPinningPreviousMarkedTime A k).val := by omega
  dsimp only
  rw [he]


theorem actual_gap_coefficients_eq_kernel {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (g : ℕ+) :
    (fun n => walkCollisionProbability hd (n + 1) /
      (walkCollisionGreenFunction hd).toReal) (g.val - 1) =
        walkPinningRenewalKernel hd hd3 g := by
  have he : (g.val - 1) + 1 = g.val := by have hg := g.pos; omega
  dsimp only [walkPinningRenewalKernel]
  rw [he]

/-- The coefficient indexed by n is the actual positive gap n+1. -/
theorem actual_gap_coefficients_pos {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) (n : ℕ) :
    0 < walkCollisionProbability hd (n + 1) / (walkCollisionGreenFunction hd).toReal :=
  walkPinningRenewalKernel_pos hd hd3 ⟨n + 1, Nat.succ_pos _⟩

theorem actual_gap_coefficients_summable {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) :
    Summable (fun n : ℕ =>
      walkCollisionProbability hd (n + 1) / (walkCollisionGreenFunction hd).toReal) := by
  change Summable ((walkPinningRenewalKernel hd hd3) ∘ Equiv.pnatEquivNat.symm)
  exact Equiv.pnatEquivNat.symm.summable_iff.mpr (walkPinningRenewalKernel_summable hd hd3)

theorem actual_gap_coefficients_tsum {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) :
    (∑' n : ℕ, walkCollisionProbability hd (n + 1) /
      (walkCollisionGreenFunction hd).toReal) = 1 := by
  change (∑' n : ℕ, walkPinningRenewalKernel hd hd3 (Equiv.pnatEquivNat.symm n)) = 1
  rw [Equiv.tsum_eq, tsum_walkPinningRenewalKernel hd hd3]

/-- The terminal cut of the already checked chain decomposition is the
finite last-gap equation, including a possible empty left chain. -/
theorem finite_chain_last_gap (w : ℕ → ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    finiteConstrainedChainSum w n =
      ∑ i ∈ Finset.range n, finiteConstrainedChainSum w i * w i n := by
  have h := finiteConstrainedChainSum_straddling w ⟨n, hn⟩ n le_rfl
  change finiteConstrainedChainSum w n = ∑ i ∈ Finset.range n,
    finiteConstrainedChainSum w i * (w i n + ∑ k ∈ Finset.Icc n (n - 1),
      w i k * finiteTerminalChainSum w k (Finset.Icc (k + 1) (n - 1)) n) at h
  have hempty : Finset.Icc n (n - 1) = ∅ :=
    Finset.Icc_eq_empty_of_lt (by omega)
  simpa only [hempty, Finset.sum_empty, add_zero] using h

/-- Evaluate the literal finite chain sum as the existing homogeneous mass. -/
theorem homogeneous_chain_sum_eq_mass (q : ℕ → ℝ) (t : ℕ) :
    finiteConstrainedChainSum (fun i j => q (j - i - 1)) t =
      DirectedPolymer.renewalMassFunction (fun _ g => q (g.val - 1)) 0 t (Nat.zero_le _) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => rw [finiteConstrainedChainSum_zero, homogeneous_mass_zero]
    | succ n =>
      rw [finite_chain_last_gap _ (n + 1) (by omega), homogeneous_mass_last_gap]
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i < n + 1 := Finset.mem_range.mp hi
      rw [ih i hin]
      have he : (n + 1 - i) - 1 = n - i := by omega
      rw [he]

theorem homogeneous_chain_weight_add (q : ℕ → ℝ) (a : ℕ) (B : Finset ℕ) :
    finiteChainWeight (fun i j => q (j - i - 1)) a (B.map (addLeftEmbedding a)) =
      finiteChainWeight (fun i j => q (j - i - 1)) 0 B := by
  simpa only [Nat.add_zero, Nat.add_sub_add_left] using
    ConstrainedSummability.finiteChainWeight_add (fun i j => q (j - i - 1)) a 0 B

/-- The original source carrier has exactly the homogeneous positive-gap mass.
This finite identity uses no positivity or summability assumption on q. -/
theorem source_pattern_normalizer_eq_mass {N : ℕ} (q : ℕ → ℝ)
    (a b : Fin (N + 1)) (hab : a ≤ b) :
    (∑ A : {A : Finset ↥(Finset.Icc (1 : ℕ) N) //
      (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
        max a.val (A.sup (fun k => k.val)) = b.val},
      ∏ k ∈ A.val, q (k.val - max a.val (walkPinningPreviousMarkedTime A.val k).val - 1)) =
      DirectedPolymer.renewalMassFunction (fun _ g => q (g.val - 1))
        0 (b.val - a.val) (Nat.zero_le _) := by
  calc
    _ = ∑ A : {A : Finset ↥(Finset.Icc (1 : ℕ) N) //
        (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
          max a.val (A.sup (fun k => k.val)) = b.val},
        finiteChainWeight (fun i j => q (j - i - 1)) a.val
          (A.val.map (Function.Embedding.subtype _)) := by
      apply Finset.sum_congr rfl
      intro A _
      exact source_weight_eq_chain q a A.val (fun k hk => (A.property.1 k hk).1)
    _ = ∑ B ∈ (Finset.Icc 1 (b.val - a.val)).powerset,
        if B.sup id = b.val - a.val then
          finiteChainWeight (fun i j => q (j - i - 1)) a.val
            (B.map (addLeftEmbedding a.val)) else 0 :=
      sum_source_patterns_eq_shifted a b hab _
    _ = finiteConstrainedChainSum (fun i j => q (j - i - 1)) (b.val - a.val) := by
      simp only [homogeneous_chain_weight_add, finiteConstrainedChainSum]
    _ = _ := homogeneous_chain_sum_eq_mass q (b.val - a.val)

/-- The denominator in the approved conditional law is exactly the homogeneous
renewal mass at physical distance b-a. In dimensions at least three the actual
coefficients form a proper probability law, as proved above. -/
theorem actual_pattern_normalizer_eq_mass {d N : ℕ} (hd : 0 < d)
    (a b : Fin (N + 1)) (hab : a ≤ b) :
    (∑ A : {A : Finset ↥(Finset.Icc (1 : ℕ) N) //
      (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
        max a.val (A.sup (fun k => k.val)) = b.val},
      ∏ k ∈ A.val, walkCollisionProbability hd
        (k.val - max a.val (walkPinningPreviousMarkedTime A.val k).val) /
          (walkCollisionGreenFunction hd).toReal) =
      DirectedPolymer.renewalMassFunction
        (fun _ g => walkCollisionProbability hd ((g.val - 1) + 1) /
          (walkCollisionGreenFunction hd).toReal)
        0 (b.val - a.val) (Nat.zero_le _) := by
  calc
    _ = ∑ A : {A : Finset ↥(Finset.Icc (1 : ℕ) N) //
        (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
          max a.val (A.sup (fun k => k.val)) = b.val},
        ∏ k ∈ A.val, (fun n => walkCollisionProbability hd (n + 1) /
          (walkCollisionGreenFunction hd).toReal)
            (k.val - max a.val (walkPinningPreviousMarkedTime A.val k).val - 1) := by
      apply Finset.sum_congr rfl
      intro A _
      exact actual_weight_eq_coefficients hd a A.val (fun k hk => (A.property.1 k hk).1)
    _ = _ := source_pattern_normalizer_eq_mass
      (fun n => walkCollisionProbability hd (n + 1) / (walkCollisionGreenFunction hd).toReal)
      a b hab

theorem actual_homogeneous_mass_pos {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) (t : ℕ) :
    0 < DirectedPolymer.renewalMassFunction
      (fun _ g => walkCollisionProbability hd ((g.val - 1) + 1) /
        (walkCollisionGreenFunction hd).toReal) 0 t (Nat.zero_le _) := by
  have h := Providers.conditional_renewal_normalizing_sum_pos hd hd3
    (0 : Fin (t + 1)) ⟨t, Nat.lt_succ_self t⟩ (Fin.zero_le _)
  dsimp only at h
  have he := actual_pattern_normalizer_eq_mass hd
    (0 : Fin (t + 1)) ⟨t, Nat.lt_succ_self t⟩ (Fin.zero_le _)
  have hp := lt_of_lt_of_eq h he
  simpa only [Fin.val_zero, Nat.sub_zero] using hp

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
