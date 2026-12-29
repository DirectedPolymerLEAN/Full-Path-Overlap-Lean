module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingShift
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin

/-! The straddling identity with literal suffix duration N-k, including the
empty suffix at k=N, and the reversed integer indexing used in the recurrence. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
open RenewalComparison
public section

theorem finiteConstrainedChainSum_straddling_interval (w : ℕ → ℕ → ℝ)
    (L : ℕ+) (N : ℕ) (hLN : L.val ≤ N) :
    finiteConstrainedChainSum w N =
      ∑ i ∈ Finset.range L.val, finiteConstrainedChainSum w i *
        ∑ k ∈ Finset.Icc L.val N, w i k *
          finiteConstrainedChainSum (fun a b => w (k + a) (k + b)) (N - k) := by
  rw [finiteConstrainedChainSum_straddling w L N hLN]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : ℝ => finiteConstrainedChainSum w i * x)
  have hset : Finset.Icc L.val N = insert N (Finset.Icc L.val (N - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    have hL := L.pos
    omega
  have hnot : N ∉ Finset.Icc L.val (N - 1) := by
    intro h
    have h' := (Finset.mem_Icc.mp h).2
    have hN := L.pos.trans_le hLN
    omega
  rw [hset, Finset.sum_insert hnot, Nat.sub_self, finiteConstrainedChainSum_zero, mul_one]
  apply congrArg (fun x : ℝ => w i N + x)
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k < N := by
    have h := Finset.mem_Icc.mp hk
    have hN := L.pos.trans_le hLN
    omega
  rw [finiteTerminalChainSum_eq_shifted_constrained w k N hkN]

theorem sum_Icc_reverse (L N : ℕ) (hLN : L ≤ N) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc L N, f k) = ∑ j ∈ Finset.range (N - L + 1), f (N - j) := by
  have h := Finset.sum_Ico_reflect f 0 (m := N - L + 1) (n := N) (by omega)
  have hlow : N + 1 - (N - L + 1) = L := by omega
  have hset : Finset.Ico L (N + 1) = Finset.Icc L N := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  simpa only [Nat.Ico_zero_eq_range, hlow, Nat.sub_zero, hset] using h.symm

theorem finiteConstrainedChainSum_straddling_fin (w : ℕ → ℕ → ℝ)
    (L : ℕ+) (N : ℕ) (hLN : L.val ≤ N) :
    finiteConstrainedChainSum w N =
      ∑ i : Fin L.val, finiteConstrainedChainSum w i.val *
        ∑ j : Fin (N - L.val + 1), w i.val (N - j.val) *
          finiteConstrainedChainSum
            (fun a b => w ((N - j.val) + a) ((N - j.val) + b)) j.val := by
  rw [finiteConstrainedChainSum_straddling_interval w L N hLN, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : ℝ => finiteConstrainedChainSum w i.val * x)
  rw [sum_Icc_reverse L.val N hLN, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have hjN : j.val ≤ N := by have hj := j.isLt; omega
  rw [Nat.sub_sub_self hjN]

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
