module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.RewardBounds
public import LeanPractice.PathOverlap.Internal.RenewalComparison.FiniteChains
import Mathlib.Tactic

/-! Pointwise crossing and reward removal in one block. This finite algebra
is conditional on the crossing estimate; it does not assert independence. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
public section

theorem finiteChainWeight_mul_scalar (w : ℕ → ℕ → ℝ) (z : ℝ) (p : ℕ) (A : Finset ℕ) :
    finiteChainWeight (fun i j => z * w i j) p A = z ^ A.card * finiteChainWeight w p A := by
  unfold finiteChainWeight
  rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem finiteChainWeight_nonneg_of_nonneg (w : ℕ → ℕ → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (p : ℕ) (A : Finset ℕ) :
    0 ≤ finiteChainWeight w p A :=
  Finset.prod_nonneg (fun k _ => hw _ k)

/-- All rewards in the block are counted, including its first mark. The
crossing factor is bounded before averaging; every internal transition remains. -/
theorem block_chain_pointwise_reduction (w : ℕ → ℕ → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (C k : ℝ) (L : ℕ+) (p : ℕ)
    (A : Finset ℕ) (hA : A.Nonempty) (hcard : A.card ≤ L.val)
    (hp : p ≤ A.min' hA) (hcross : w p (A.min' hA) ≤ C * k) :
    finiteChainWeight (fun i j => (1 + 1 / (L : ℝ)) * w i j) p A ≤
      (C * Real.exp 1) * k * finiteChainWeight w (A.min' hA) (A.erase (A.min' hA)) := by
  let a := A.min' hA
  have ha : a ∈ A := A.min'_mem hA
  have horder : ∀ j ∈ A.erase a, a < j := by
    intro j hj
    obtain ⟨hne, hjA⟩ := Finset.mem_erase.mp hj
    have hmin := A.min'_le j hjA
    dsimp only [a]
    omega
  have hsplit : finiteChainWeight w p A = w p a * finiteChainWeight w a (A.erase a) := by
    calc
      _ = finiteChainWeight w p (insert a (A.erase a)) := by rw [Finset.insert_erase ha]
      _ = _ := finiteChainWeight_insert_min w p a (A.erase a) hp horder
  have hint : 0 ≤ finiteChainWeight w a (A.erase a) :=
    finiteChainWeight_nonneg_of_nonneg w hw a (A.erase a)
  rw [finiteChainWeight_mul_scalar, hsplit]
  calc
    _ ≤ Real.exp 1 * (w p a * finiteChainWeight w a (A.erase a)) :=
      mul_le_mul_of_nonneg_right ((integer_scale_reward_bounds L).2.2 A.card hcard)
        (mul_nonneg (hw p a) hint)
    _ ≤ Real.exp 1 * ((C * k) * finiteChainWeight w a (A.erase a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcross hint) (Real.exp_pos 1).le
    _ = _ := by ring

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
