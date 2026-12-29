module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-!
Finite summation by parts for the renewal comparison. A larger survival function
makes every bounded increasing gap test larger. Only finitely many increments
are used, so no infinite coupling or limit exchange is needed. The summation by
parts identity is Mathlib's implementation by Dylan MacKenzie, imported here.
-/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.RenewalComparison
public section

theorem sum_mul_le_of_prefix_le (a b w : ℕ → ℝ) (N : ℕ)
    (hprefix : ∀ k, k ≤ N → (∑ j ∈ Finset.range k, a j) ≤ ∑ j ∈ Finset.range k, b j)
    (hw0 : ∀ j, 0 ≤ w j) (hw : Antitone w) :
    (∑ j ∈ Finset.range N, a j * w j) ≤ ∑ j ∈ Finset.range N, b j * w j := by
  have ha := Finset.sum_range_by_parts' a w N
  have hb := Finset.sum_range_by_parts' b w N
  simp only [smul_eq_mul] at ha hb
  rw [ha, hb]
  apply sub_le_sub
  · exact mul_le_mul_of_nonneg_right (hprefix N le_rfl) (hw0 _)
  · apply Finset.sum_le_sum
    intro j hj
    have hjN : j + 1 ≤ N := by have := Finset.mem_range.mp hj; omega
    exact mul_le_mul_of_nonpos_right (hprefix (j + 1) hjN)
      (sub_nonpos.mpr (hw (Nat.le_succ j)))

theorem one_sub_prefix_add_weighted_le (a b f : ℕ → ℝ) (N : ℕ)
    (hprefix : ∀ k, k ≤ N → (∑ j ∈ Finset.range k, b j) ≤ ∑ j ∈ Finset.range k, a j)
    (hf1 : ∀ j, f j ≤ 1) (hf : Monotone f) :
    1 - (∑ j ∈ Finset.range N, a j) + (∑ j ∈ Finset.range N, a j * f j) ≤
      1 - (∑ j ∈ Finset.range N, b j) + (∑ j ∈ Finset.range N, b j * f j) := by
  have h := sum_mul_le_of_prefix_le b a (fun j => 1 - f j) N hprefix
    (fun j => sub_nonneg.mpr (hf1 j)) (fun i j hij => sub_le_sub_left (hf hij) 1)
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at h
  linarith only [h]

/-- Finite prefix and complementary survival split a summable probability mass. -/
theorem prefix_add_tail_eq_one (a : ℕ → ℝ) (ha : HasSum a 1) (N : ℕ) :
    (∑ j ∈ Finset.range N, a j) + (∑' j : ℕ, if N ≤ j then a j else 0) = 1 := by
  have h := ha.summable.sum_add_tsum_compl (s := Finset.range N)
  rw [ha.tsum_eq, tsum_subtype] at h
  simpa only [Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe,
    Finset.mem_range, not_lt] using h

theorem pnat_tail_eq_nat (R : ℕ+ → ℝ) (N : ℕ) :
    (∑' r : ℕ+, if N < (r : ℕ) then R r else 0) =
      ∑' j : ℕ, if N ≤ j then R (Nat.succPNat j) else 0 := by
  have h := (Equiv.pnatEquivNat.symm.tsum_eq
    (fun r : ℕ+ => if N < (r : ℕ) then R r else 0)).symm
  simpa only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, Nat.lt_succ_iff] using h

theorem pnat_prefix_add_tail_eq_one (R : ℕ+ → ℝ) (hR : HasSum R 1) (N : ℕ) :
    (∑ j ∈ Finset.range N, R (Nat.succPNat j)) +
      (∑' r : ℕ+, if N < (r : ℕ) then R r else 0) = 1 := by
  have hnat : HasSum (fun j : ℕ => R (Nat.succPNat j)) 1 :=
    Equiv.pnatEquivNat.symm.hasSum_iff.mpr hR
  rw [pnat_tail_eq_nat]
  exact prefix_add_tail_eq_one _ hnat N

theorem prefix_le_of_survival_le (R S : ℕ+ → ℝ) (hR : HasSum R 1) (hS : HasSum S 1)
    (htail : ∀ m : ℕ+, (∑' r : ℕ+, if m ≤ r then R r else 0) ≤
      ∑' r : ℕ+, if m ≤ r then S r else 0) (N : ℕ) :
    (∑ j ∈ Finset.range N, S (Nat.succPNat j)) ≤
      ∑ j ∈ Finset.range N, R (Nat.succPNat j) := by
  have hr := pnat_prefix_add_tail_eq_one R hR N
  have hs := pnat_prefix_add_tail_eq_one S hS N
  have ht := htail (Nat.succPNat N)
  have ht' : (∑' r : ℕ+, if N < (r : ℕ) then R r else 0) ≤
      ∑' r : ℕ+, if N < (r : ℕ) then S r else 0 := by
    simpa only [show ∀ r : ℕ+, Nat.succPNat N ≤ r ↔ N < (r : ℕ) by
      intro r; change N + 1 ≤ (r : ℕ) ↔ N < (r : ℕ); omega] using ht
  linarith only [hr, hs, ht']

theorem renewal_gap_transition_le_of_survival_le
    (R S : ℕ+ → ℝ) (hR : HasSum R 1) (hS : HasSum S 1)
    (htail : ∀ m : ℕ+, (∑' r : ℕ+, if m ≤ r then R r else 0) ≤
      ∑' r : ℕ+, if m ≤ r then S r else 0)
    (F : ℕ → ℝ) (hF : Antitone F) (hF1 : ∀ n, F n ≤ 1)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ) :
    (∑' r : ℕ+, if N < (r : ℕ) then R r else 0) +
        q * (∑ j ∈ Finset.range N, R (Nat.succPNat j) * F (N - (j + 1))) ≤
      (∑' r : ℕ+, if N < (r : ℕ) then S r else 0) +
        q * (∑ j ∈ Finset.range N, S (Nat.succPNat j) * F (N - (j + 1))) := by
  have hf1 (j : ℕ) : q * F (N - (j + 1)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hF1 _) hq0).trans (by simpa only [mul_one] using hq1)
  have hf : Monotone (fun j : ℕ => q * F (N - (j + 1))) := by
    intro j k hjk
    apply mul_le_mul_of_nonneg_left _ hq0
    exact hF (by omega)
  have h := one_sub_prefix_add_weighted_le
    (fun j => R (Nat.succPNat j)) (fun j => S (Nat.succPNat j))
    (fun j => q * F (N - (j + 1))) N
    (fun k _ => prefix_le_of_survival_le R S hR hS htail k) hf1 hf
  have hr := pnat_prefix_add_tail_eq_one R hR N
  have hs := pnat_prefix_add_tail_eq_one S hS N
  have hmul (T : ℕ+ → ℝ) :
      (∑ j ∈ Finset.range N, T (Nat.succPNat j) * (q * F (N - (j + 1)))) =
        q * (∑ j ∈ Finset.range N, T (Nat.succPNat j) * F (N - (j + 1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hmul R, hmul S] at h
  linarith only [h, hr, hs]

end
end LeanPractice.PathOverlap.Internal.RenewalComparison
