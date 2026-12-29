module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
A finite directed chain estimate. Each subset is read in increasing time order.
A nonnegative function P that bounds its one-step weighted continuation also
bounds the sum of weights of all chains reaching the terminal time. This is the
finite-horizon induction used in the renewal comparison; no infinite adaptive
process needs to be constructed.
-/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.RenewalComparison
public section

@[expose] noncomputable def finiteChainWeight (w : ℕ → ℕ → ℝ) (i : ℕ) (A : Finset ℕ) : ℝ :=
  ∏ k ∈ A, w (max i ((A.filter (fun j => j < k)).sup id)) k

@[expose] noncomputable def finiteTerminalChainSum
    (w : ℕ → ℕ → ℝ) (i : ℕ) (S : Finset ℕ) (N : ℕ) : ℝ :=
  ∑ A ∈ S.powerset, finiteChainWeight w i (insert N A)

@[simp] theorem finiteChainWeight_singleton (w : ℕ → ℕ → ℝ) (i N : ℕ) :
    finiteChainWeight w i {N} = w i N := by
  simp [finiteChainWeight]

@[simp] theorem finiteTerminalChainSum_empty (w : ℕ → ℕ → ℝ) (i N : ℕ) :
    finiteTerminalChainSum w i ∅ N = w i N := by
  simp [finiteTerminalChainSum]

theorem finiteChainWeight_insert_min (w : ℕ → ℕ → ℝ) (i a : ℕ) (A : Finset ℕ)
    (hia : i ≤ a) (hA : ∀ k ∈ A, a < k) :
    finiteChainWeight w i (insert a A) = w i a * finiteChainWeight w a A := by
  have ha : a ∉ A := fun h => (lt_irrefl a) (hA a h)
  have hfilter : A.filter (fun j => j < a) = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun j hj => not_lt.mpr (hA j hj).le)
  unfold finiteChainWeight
  rw [Finset.prod_insert ha]
  apply congrArg₂ (fun x y : ℝ => x * y)
  · simp only [Finset.filter_insert, lt_self_iff_false, ite_false, hfilter,
      Finset.sup_empty, bot_eq_zero, Nat.max_zero]
  · apply Finset.prod_congr rfl
    intro k hk
    simp only [Finset.filter_insert, hA k hk, ite_true, Finset.sup_insert]
    simp only [id_eq, ← max_assoc, max_eq_right hia]

theorem finiteTerminalChainSum_insert_min (w : ℕ → ℕ → ℝ) (i a N : ℕ) (S : Finset ℕ)
    (hia : i ≤ a) (haN : a < N) (hS : ∀ k ∈ S, a < k) :
    finiteTerminalChainSum w i (insert a S) N =
      finiteTerminalChainSum w i S N + w i a * finiteTerminalChainSum w a S N := by
  have ha : a ∉ S := fun h => (lt_irrefl a) (hS a h)
  unfold finiteTerminalChainSum
  rw [Finset.sum_powerset_insert ha, Finset.mul_sum]
  apply congrArg (fun x : ℝ => (∑ A ∈ S.powerset, finiteChainWeight w i (insert N A)) + x)
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.insert_comm]
  apply finiteChainWeight_insert_min w i a _ hia
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl | hk
  · exact haN
  · exact hS k ((Finset.mem_powerset.mp hA) hk)

/-- Bound each first departure by a one-step potential. All continuation
premises concern internal vertices of S; none is a frozen theorem hypothesis. -/
theorem finiteTerminalChainSum_le_row (w : ℕ → ℕ → ℝ) (P : ℕ → ℝ) (N : ℕ)
    (hw : ∀ i j, 0 ≤ w i j) (S : Finset ℕ) (i : ℕ)
    (hSN : ∀ j ∈ S, j < N) (hiS : ∀ j ∈ S, i < j)
    (hrow : ∀ a ∈ S, w a N +
      (∑ j ∈ S.filter (fun j => a < j), w a j * P j) ≤ P a) :
    finiteTerminalChainSum w i S N ≤ w i N + ∑ j ∈ S, w i j * P j := by
  induction S using Finset.induction_on_min generalizing i with
  | empty => simp
  | insert a S hmin ih =>
    have ha : a ∉ S := fun h => (lt_irrefl a) (hmin a h)
    have haN : a < N := hSN a (Finset.mem_insert_self _ _)
    have hia : i < a := hiS a (Finset.mem_insert_self _ _)
    have hSN' : ∀ j ∈ S, j < N := fun j hj => hSN j (Finset.mem_insert_of_mem hj)
    have hiS' : ∀ j ∈ S, i < j := fun j hj => hiS j (Finset.mem_insert_of_mem hj)
    have hrow' : ∀ b ∈ S, w b N +
        (∑ j ∈ S.filter (fun j => b < j), w b j * P j) ≤ P b := by
      intro b hb
      have h := hrow b (Finset.mem_insert_of_mem hb)
      simpa only [Finset.filter_insert, not_lt.mpr (hmin b hb).le, ite_false] using h
    have hi := ih i hSN' hiS' hrow'
    have hcont := ih a hSN' hmin hrow'
    have hrowa := hrow a (Finset.mem_insert_self _ _)
    have hfilter : (insert a S).filter (fun j => a < j) = S := by
      rw [Finset.filter_insert]
      simp only [lt_self_iff_false, ite_false]
      exact Finset.filter_eq_self.mpr hmin
    rw [hfilter] at hrowa
    have haBound : finiteTerminalChainSum w a S N ≤ P a := hcont.trans hrowa
    rw [finiteTerminalChainSum_insert_min w i a N S hia.le haN hmin, Finset.sum_insert ha]
    have hmul := mul_le_mul_of_nonneg_left haBound (hw i a)
    linarith only [hi, hmul]

/-- The full interval version of the finite directed-chain bound. -/
theorem finiteTerminalChainSum_le (w : ℕ → ℕ → ℝ) (P : ℕ → ℝ) (N : ℕ)
    (hN : 0 < N) (hw : ∀ i j, 0 ≤ w i j)
    (hrow : ∀ i, i < N → w i N +
      (∑ j ∈ Finset.Icc (i + 1) (N - 1), w i j * P j) ≤ P i) :
    finiteTerminalChainSum w 0 (Finset.Icc 1 (N - 1)) N ≤ P 0 := by
  have hSN : ∀ j ∈ Finset.Icc 1 (N - 1), j < N := by
    intro j hj
    have := Finset.mem_Icc.mp hj
    omega
  have hiS : ∀ j ∈ Finset.Icc 1 (N - 1), 0 < j := by
    intro j hj
    exact (Finset.mem_Icc.mp hj).1
  have hinner : ∀ a ∈ Finset.Icc 1 (N - 1), w a N +
      (∑ j ∈ (Finset.Icc 1 (N - 1)).filter (fun j => a < j), w a j * P j) ≤ P a := by
    intro a ha
    have hfilter : (Finset.Icc 1 (N - 1)).filter (fun j => a < j) =
        Finset.Icc (a + 1) (N - 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilter]
    exact hrow a (hSN a ha)
  have h := finiteTerminalChainSum_le_row w P N hw (Finset.Icc 1 (N - 1)) 0 hSN hiS hinner
  exact h.trans (by simpa only [Nat.zero_add] using hrow 0 hN)

end
end LeanPractice.PathOverlap.Internal.RenewalComparison
