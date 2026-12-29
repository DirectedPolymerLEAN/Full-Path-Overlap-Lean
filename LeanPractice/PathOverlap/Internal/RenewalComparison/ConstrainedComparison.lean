module

public import LeanPractice.PathOverlap.Internal.RenewalComparison.GapLaw
public import LeanPractice.PathOverlap.Internal.RenewalComparison.CountRecurrence
public import LeanPractice.PathOverlap.Internal.RenewalComparison.MarkedChains
public import LeanPractice.PathOverlap.Internal.RenewalComparison.FiniteRenewalComparison
import Drafts.PathOverlap.Frozen.WalkPinningTwoStepTiltRenewalAnnealedIdentity
import LeanPractice.PathOverlap.Internal.PathConcatenation
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-!
The actual constrained walk observable is bounded by the literal homogeneous
renewal-count expectation. The two implementation premises (a common dominating
law and the contact loss) are supplied separately inside the frozen provider.
-/

open scoped BigOperators Classical ENNReal
namespace LeanPractice.PathOverlap.Internal.RenewalComparison
public section

theorem positive_window_sum_eq_range (N : ℕ) (f : ℕ+ → ℝ) :
    (∑ r : ↥(Finset.Icc (1 : ℕ) N),
      f ⟨r.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp r.property).1⟩) =
      ∑ k ∈ Finset.range N, f (Nat.succPNat k) := by
  calc
    _ = ∑ k : Fin N, f (Nat.succPNat k.val) :=
      ((timeIndexEquiv N).sum_comp _).symm
    _ = _ := Fin.sum_univ_eq_sum_range (fun k => f (Nat.succPNat k)) N

theorem renewal_count_transform_first_gap_range (K : PMF ℕ+) (a : ℝ)
    (N : ℕ) (hN : 0 < N) :
    renewalCountLaplaceTransform K a N =
      (∑' r : ℕ+, if N < (r : ℕ) then (K r).toReal else 0) +
        Real.exp (-a) * (∑ k ∈ Finset.range N,
          (K (Nat.succPNat k)).toReal * renewalCountLaplaceTransform K a (N - (k + 1))) := by
  have hw := positive_window_sum_eq_range N (fun r =>
    (K r).toReal * renewalCountLaplaceTransform K a (N - (r : ℕ)))
  change (∑ r : ↥(Finset.Icc (1 : ℕ) N),
      (K ⟨r.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp r.property).1⟩).toReal *
        renewalCountLaplaceTransform K a (N - r.val)) =
      ∑ k ∈ Finset.range N, (K (Nat.succPNat k)).toReal *
        renewalCountLaplaceTransform K a (N - (k + 1)) at hw
  rw [renewal_count_transform_first_gap K a N hN, hw]

theorem pmf_real_hasSum (K : PMF ℕ+) : HasSum (fun r : ℕ+ => (K r).toReal) 1 := by
  have hs := ENNReal.summable_toReal K.tsum_coe_ne_top
  have hm : (∑' r : ℕ+, (K r).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun r => K.apply_ne_top r), K.tsum_coe]
    rfl
  exact hm ▸ hs.hasSum

theorem two_step_tilt_constrained_le_count
    {d : ℕ} (hd : 0 < d) (hd4 : 4 ≤ d)
    (t : ℝ) (ht : 0 < t) (htd : t < (2 * (d : ℝ))⁻¹)
    (K : PMF ℕ+) (a : ℝ) (ha : 0 ≤ a)
    (htail : ∀ (i : ℕ) (n : ℕ+),
      (∑' r : ℕ+, if n ≤ r then walkPinningTwoStepTiltRenewalKernel hd
        (Nat.le_trans (Nat.le_succ 3) hd4) t ht.le htd i (i + (r : ℕ))
        (Nat.lt_add_of_pos_right r.pos) else 0) ≤
          ∑' r : ℕ+, if n ≤ r then (K r).toReal else 0)
    (hcontact : ∀ i : ℕ,
      ((1 + t ^ 2) / (walkCollisionGreenFunction hd).toReal) *
        (if Even i then (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht.le htd).toReal
        else (walkPinningTwoStepTiltOddStartGreenFunction hd t ht.le htd).toReal) ≤
          Real.exp (-a))
    (N : ℕ) (hN : 0 < N) :
    walkPinningTwoStepTiltExpectation hd t ht.le htd
      (fun s : WalkSteps d N => walkPinningRenewalConstrainedPartitionFunction hd
        (Nat.le_trans (Nat.le_succ 3) hd4) (1 + t ^ 2) s) ≤
      renewalCountLaplaceTransform K a N := by
  let hd3 := Nat.le_trans (Nat.le_succ 3) hd4
  let R : ℕ → ℕ+ → ℝ := fun i r => walkPinningTwoStepTiltRenewalKernel hd hd3 t ht.le htd
    i (i + (r : ℕ)) (Nat.lt_add_of_pos_right r.pos)
  let q := Real.exp (-a)
  have hR0 : ∀ i r, 0 ≤ R i r := fun i r =>
    RenewalPreparation.kernel_nonneg hd hd3 t ht.le htd _ _ _
  have hR : ∀ i, HasSum (R i) 1 :=
    twoStepTilt_renewal_kernel_hasSum hd hd3 t ht.le htd
  have hchain := finite_terminal_chain_le_of_survival_recursion R (fun r => (K r).toReal)
    hR0 hR (pmf_real_hasSum K) htail
    (renewalCountLaplaceTransform K a) (renewal_count_transform_zero K a)
    (renewal_count_transform_antitone K a ha) (renewal_count_transform_le_one K a ha)
    q (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
    (renewal_count_transform_first_gap_range K a) N hN
  have hedge (i j : ℕ) (hij : i < j) :
      renewalEdgeWeight R q i j = q *
        walkPinningTwoStepTiltRenewalKernel hd hd3 t ht.le htd i j hij := by
    unfold renewalEdgeWeight
    rw [dite_eq_left hij]
    dsimp only [R]
    change q * walkPinningTwoStepTiltRenewalKernel hd hd3 t ht.le htd i (i + (j - i)) _ = _
    have heq : i + (j - i) = j := by omega
    simp only [heq]
  rw [walk_pinning_two_step_tilt_renewal_annealed_identity hd hd4 t ht htd
    (1 + t ^ 2) (by nlinarith only [sq_pos_of_pos ht]) N hN]
  calc
    _ ≤ ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
        if A.sup (fun k => k.val) = N then
          ∏ k ∈ A, renewalEdgeWeight R q (walkPinningPreviousMarkedTime A k).val k.val
        else 0 := by
      apply Finset.sum_le_sum
      intro A _
      split_ifs
      · apply Finset.prod_le_prod₀
        · intro k _
          apply mul_nonneg
          · apply mul_nonneg
            · exact div_nonneg (by positivity) ENNReal.toReal_nonneg
            · split_ifs <;> exact ENNReal.toReal_nonneg
          · exact RenewalPreparation.kernel_nonneg hd hd3 t ht.le htd _ _ _
        · intro k _
          rw [hedge _ _ (walkPinningPreviousMarkedTime_lt A k)]
          exact mul_le_mul_of_nonneg_right (hcontact _)
            (RenewalPreparation.kernel_nonneg hd hd3 t ht.le htd _ _ _)
      · exact le_rfl
    _ = finiteTerminalChainSum (renewalEdgeWeight R q) 0 (Finset.Icc 1 (N - 1)) N :=
      sum_marked_chains_eq_terminal_chain_sum _ N hN
    _ ≤ _ := hchain

end
end LeanPractice.PathOverlap.Internal.RenewalComparison
