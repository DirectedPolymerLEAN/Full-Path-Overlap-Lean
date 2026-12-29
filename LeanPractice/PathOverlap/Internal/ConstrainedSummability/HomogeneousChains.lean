module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingShift
public import LeanPractice.PathOverlap.Internal.DefectiveConvolution
import Mathlib.Tactic

/-! Finite homogeneous renewal chains and the defective convolution criterion.
These are ordinary conditional analysis lemmas. Actual block estimates and
smallness of the chosen kernel remain separate producer obligations. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
open RenewalComparison
public section

theorem finiteConstrainedChainSum_nonneg (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) (N : ℕ) :
    0 ≤ finiteConstrainedChainSum (fun i j => q (j - i)) N := by
  unfold finiteConstrainedChainSum
  apply Finset.sum_nonneg
  intro A _
  apply ite_nonneg _ le_rfl
  exact Finset.prod_nonneg (fun _ _ => hq _)

theorem homogeneous_chain_sum_first_gap (q : ℕ → ℝ) (N : ℕ) (hN : 0 < N) :
    finiteConstrainedChainSum (fun i j => q (j - i)) N =
      q N + ∑ k ∈ Finset.Icc 1 (N - 1),
        q k * finiteConstrainedChainSum (fun i j => q (j - i)) (N - k) := by
  have h := finiteConstrainedChainSum_straddling (fun i j => q (j - i)) 1 N hN
  simp only [PNat.one_coe, Finset.range_one, Finset.sum_singleton,
    finiteConstrainedChainSum_zero, one_mul, Nat.sub_zero] at h
  rw [h]
  apply congrArg (fun x : ℝ => q N + x)
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k < N := by have := (Finset.mem_Icc.mp hk).2; omega
  rw [finiteTerminalChainSum_eq_shifted_constrained _ k N hkN]
  simp only [Nat.add_sub_add_left]

theorem homogeneous_chain_sum_convolution (q : ℕ → ℝ) (hq0 : q 0 = 0) (N : ℕ) :
    finiteConstrainedChainSum (fun i j => q (j - i)) N =
      (if N = 0 then 1 else 0) +
        ∑ k ∈ Finset.range (N + 1),
          q k * finiteConstrainedChainSum (fun i j => q (j - i)) (N - k) := by
  by_cases hN0 : N = 0
  · subst N
    simp [hq0]
  have hN : 0 < N := Nat.pos_of_ne_zero hN0
  rw [ite_eq_right hN0, zero_add, homogeneous_chain_sum_first_gap q N hN]
  have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 N := by simp
  rw [hset, Finset.sum_insert h0, hq0, zero_mul, zero_add]
  have htop : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn : N ∉ Finset.Icc 1 (N - 1) := by
    simp only [Finset.mem_Icc, not_and_or]
    omega
  rw [htop, Finset.sum_insert hn, Nat.sub_self, finiteConstrainedChainSum_zero, mul_one]


theorem homogeneous_chain_sum_summable (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n)
    (hq0 : q 0 = 0) (hqs : Summable q) (hqm : (∑' n, q n) < 1) :
    Summable (fun N : ℕ => finiteConstrainedChainSum (fun i j => q (j - i)) N) := by
  let a : ℕ → ℝ := fun N => finiteConstrainedChainSum (fun i j => q (j - i)) N
  let b : ℕ → ℝ := fun N => if N = 0 then 1 else 0
  have hb : Summable b := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    exact ite_eq_right (by simpa only [Finset.mem_singleton] using hn)
  apply (summable_of_defective_convolution a b q
    (finiteConstrainedChainSum_nonneg q hq) (fun n => ite_nonneg zero_le_one le_rfl)
    hq hb hqs hqm ?_).1
  intro N
  exact (homogeneous_chain_sum_convolution q hq0 N).le

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
