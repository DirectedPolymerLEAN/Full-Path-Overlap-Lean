module

public import LeanPractice.PathOverlap.Internal.FiniteRevealFiltration
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.PNat.Interval
import Mathlib.Tactic

/-! Flattened reveal sums equal sums over the manuscript's positive times. -/
open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

theorem sum_reveal_rows (m N : ℕ+) (f : ℕ+ → ℕ → ℝ) :
    (∑ r ∈ Finset.range (N.val * m.val), f (revealRow m r) (r % m.val)) =
      ∑ n ∈ Finset.Icc (1 : ℕ+) N, ∑ i ∈ Finset.range m.val, f n i := by
  rw [← Finset.sum_product (Finset.Icc (1 : ℕ+) N) (Finset.range m.val)
    (fun p : ℕ+ × ℕ => f p.1 p.2)]
  apply Finset.sum_bij (fun r _ => (revealRow m r, r % m.val))
  · intro r hr
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_Icc.mpr
      constructor
      · change 1 ≤ (revealRow m r).val
        exact (revealRow m r).pos
      · exact revealRow_le_of_lt m r N.val (Finset.mem_range.mp hr)
    · exact Finset.mem_range.mpr (Nat.mod_lt r m.pos)
  · intro r hr t ht heq
    have hq := congrArg (fun p : ℕ+ × ℕ => p.1.val) heq
    have hm := congrArg (fun p : ℕ+ × ℕ => p.2) heq
    change r / m.val + 1 = t / m.val + 1 at hq
    change r % m.val = t % m.val at hm
    have hq' : r / m.val = t / m.val := Nat.add_right_cancel hq
    calc
      r = r % m.val + m.val * (r / m.val) := (Nat.mod_add_div r m.val).symm
      _ = t % m.val + m.val * (t / m.val) := by rw [hm, hq']
      _ = t := Nat.mod_add_div t m.val
  · intro p hp
    obtain ⟨hn, hi⟩ := Finset.mem_product.mp hp
    have hnN : p.1.val ≤ N.val := (Finset.mem_Icc.mp hn).2
    have hip : p.2 < m.val := Finset.mem_range.mp hi
    let r := p.1.natPred * m.val + p.2
    have hr : r < N.val * m.val := by
      have hn' : p.1.natPred + 1 ≤ N.val := by
        rw [PNat.natPred_add_one]
        exact hnN
      calc
        r < p.1.natPred * m.val + m.val := Nat.add_lt_add_left hip _
        _ = (p.1.natPred + 1) * m.val := by ring
        _ ≤ N.val * m.val := Nat.mul_le_mul_right _ hn'
    refine ⟨r, Finset.mem_range.mpr hr, ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      change r / m.val + 1 = p.1.val
      dsimp only [r]
      rw [Nat.mul_comm p.1.natPred m.val, Nat.mul_add_div m.pos, Nat.div_eq_of_lt hip, Nat.add_zero, PNat.natPred_add_one]
    · dsimp only [r]
      rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hip]
  · intro r _
    rfl

end
end LeanPractice.PathOverlap.Internal
