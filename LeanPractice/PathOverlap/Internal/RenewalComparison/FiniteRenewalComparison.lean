module

public import LeanPractice.PathOverlap.Internal.RenewalComparison.FiniteChains
public import LeanPractice.PathOverlap.Internal.RenewalComparison.TailOrder
import Mathlib.Tactic

/-!
Compare finite terminal chains with a survival recursion. The conditional
implementation premises below are later supplied by the actual tilted gap law
and the proved first-gap recursion of the frozen renewal-count expectation.
The absolute departure i always leaves the elapsed horizon N-i.
-/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.RenewalComparison
public section

/-- Local directed graph weights. Non-forward edges have zero weight. -/
@[expose] noncomputable def renewalEdgeWeight
    (R : ℕ → ℕ+ → ℝ) (q : ℝ) (i j : ℕ) : ℝ :=
  if hij : i < j then q * R i ⟨j - i, Nat.sub_pos_of_lt hij⟩ else 0

theorem renewalEdgeWeight_nonneg (R : ℕ → ℕ+ → ℝ) (q : ℝ)
    (hR : ∀ i r, 0 ≤ R i r) (hq : 0 ≤ q) (i j : ℕ) :
    0 ≤ renewalEdgeWeight R q i j := by
  unfold renewalEdgeWeight
  split_ifs
  · exact mul_nonneg hq (hR _ _)
  · exact le_rfl

theorem relative_gap_sum_eq_absolute (R : ℕ → ℕ+ → ℝ) (q : ℝ) (F : ℕ → ℝ)
    (i N : ℕ) (hiN : i < N) :
    q * (∑ k ∈ Finset.range (N - i), R i (Nat.succPNat k) * F (N - i - (k + 1))) =
      ∑ j ∈ Finset.Icc (i + 1) N, renewalEdgeWeight R q i j * F (N - j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_bij (fun k _ => i + (k + 1))
  · intro k hk
    have := Finset.mem_range.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k _ l _ h
    omega
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    refine ⟨j - i - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    have hik : i < i + (k + 1) := by omega
    have harg : (⟨i + (k + 1) - i, Nat.sub_pos_of_lt hik⟩ : ℕ+) = Nat.succPNat k :=
      Subtype.ext (by change i + (k + 1) - i = k + 1; omega)
    simp only [renewalEdgeWeight, dite_eq_left hik, harg]
    rw [show N - i - (k + 1) = N - (i + (k + 1)) by omega]
    ring

theorem absolute_gap_sum_eq_terminal_add (R : ℕ → ℕ+ → ℝ) (q : ℝ) (F : ℕ → ℝ)
    (hF0 : F 0 = 1) (i N : ℕ) (hiN : i < N) :
    (∑ j ∈ Finset.Icc (i + 1) N, renewalEdgeWeight R q i j * F (N - j)) =
      renewalEdgeWeight R q i N +
        ∑ j ∈ Finset.Icc (i + 1) (N - 1), renewalEdgeWeight R q i j * F (N - j) := by
  have hn : N - 1 + 1 = N := by omega
  have h := Finset.sum_Icc_succ_top (a := i + 1) (b := N - 1) (by omega)
    (fun j => renewalEdgeWeight R q i j * F (N - j))
  rw [hn] at h
  rw [h, Nat.sub_self, hF0, mul_one, add_comm]

theorem finite_terminal_chain_le_of_survival_recursion
    (R : ℕ → ℕ+ → ℝ) (S : ℕ+ → ℝ)
    (hR0 : ∀ i r, 0 ≤ R i r) (hR : ∀ i, HasSum (R i) 1) (hS : HasSum S 1)
    (htail : ∀ (i : ℕ) (m : ℕ+),
      (∑' r : ℕ+, if m ≤ r then R i r else 0) ≤
        ∑' r : ℕ+, if m ≤ r then S r else 0)
    (F : ℕ → ℝ) (hF0 : F 0 = 1) (hF : Antitone F) (hF1 : ∀ n, F n ≤ 1)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hrec : ∀ n, 0 < n → F n =
      (∑' r : ℕ+, if n < (r : ℕ) then S r else 0) +
        q * (∑ k ∈ Finset.range n, S (Nat.succPNat k) * F (n - (k + 1))))
    (N : ℕ) (hN : 0 < N) :
    finiteTerminalChainSum (renewalEdgeWeight R q) 0 (Finset.Icc 1 (N - 1)) N ≤ F N := by
  let P : ℕ → ℝ := fun i => F (N - i)
  have hw : ∀ i j, 0 ≤ renewalEdgeWeight R q i j :=
    renewalEdgeWeight_nonneg R q hR0 hq0
  have hrow (i : ℕ) (hiN : i < N) :
      renewalEdgeWeight R q i N +
        (∑ j ∈ Finset.Icc (i + 1) (N - 1), renewalEdgeWeight R q i j * P j) ≤ P i := by
    have hn : 0 < N - i := Nat.sub_pos_of_lt hiN
    have hstep := renewal_gap_transition_le_of_survival_le (R i) S (hR i) hS (htail i)
      F hF hF1 q hq0 hq1 (N - i)
    rw [← hrec (N - i) hn] at hstep
    have htail0 : 0 ≤ ∑' r : ℕ+, if N - i < (r : ℕ) then R i r else 0 := by
      apply tsum_nonneg
      intro r
      split_ifs
      · exact hR0 i r
      · exact le_rfl
    have hbound : q * (∑ k ∈ Finset.range (N - i),
        R i (Nat.succPNat k) * F (N - i - (k + 1))) ≤ F (N - i) := by
      linarith only [hstep, htail0]
    rw [relative_gap_sum_eq_absolute R q F i N hiN,
      absolute_gap_sum_eq_terminal_add R q F hF0 i N hiN] at hbound
    exact hbound
  have h := finiteTerminalChainSum_le (renewalEdgeWeight R q) P N hN hw hrow
  simpa only [P, Nat.sub_zero] using h

end
end LeanPractice.PathOverlap.Internal.RenewalComparison
