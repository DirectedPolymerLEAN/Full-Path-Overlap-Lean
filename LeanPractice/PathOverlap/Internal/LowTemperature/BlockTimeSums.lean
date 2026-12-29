module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Interval
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/-! Time sums for the quadratic penalty in Lacoin, arXiv:0901.0699v3, (4.57). -/

namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

/-- Physical times in block k run from (k - 1)n + 1 through kn. -/
theorem card_block_times (n k : ℕ+) :
    (Finset.Icc (Nat.succPNat ((k.val - 1) * n.val)) (k * n)).card = n.val := by
  rw [PNat.card_Icc]
  change k.val * n.val + 1 - ((k.val - 1) * n.val + 1) = n.val
  have he : (k.val - 1) * n.val + n.val = k.val * n.val := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel k.pos]
  omega

/-- A time difference in one block is at most the block length. -/
theorem time_dist_le_of_mem_block (n k : ℕ+) {i j : ℕ+}
    (hi : i ∈ Finset.Icc (Nat.succPNat ((k.val - 1) * n.val)) (k * n))
    (hj : j ∈ Finset.Icc (Nat.succPNat ((k.val - 1) * n.val)) (k * n)) :
    Nat.dist i.val j.val ≤ n.val := by
  have hcard := card_block_times n k
  rw [PNat.card_Icc] at hcard
  simp only [Finset.mem_Icc, ← PNat.coe_le_coe] at hi hj
  unfold Nat.dist
  omega

/-- Each lag occurs at most once on each side of i. The zero lag contributes zero. -/
theorem sum_one_div_time_dist_le (n : ℕ+) (hn : 1 ≤ Real.log (n.val : ℝ))
    (i : ℕ+) (T : Finset ℕ+) (hT : ∀ j ∈ T, Nat.dist i.val j.val ≤ n.val) :
    (∑ j ∈ T, 1 / (Nat.dist i.val j.val : ℝ)) ≤ 4 * Real.log (n.val : ℝ) := by
  let e (j : ℕ+) := (decide (j.val < i.val), Nat.dist i.val j.val)
  have hinj : Set.InjOn e T := by
    intro a _ b _ he
    apply PNat.coe_injective
    simp only [e, Prod.mk.injEq, decide_eq_decide, Nat.dist] at he
    omega
  calc
    _ ≤ ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (n.val + 1), 1 / (p.2 : ℝ) := by
      refine Finset.sum_le_sum_of_injOn e hinj ?_ (fun _ _ => le_rfl) ?_
      · intro p hp
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.lt_succ_of_le (hT j hj))⟩
      · exact fun p _ _ => div_nonneg zero_le_one (Nat.cast_nonneg p.2)
    _ = 2 * (harmonic n.val : ℝ) := by
      rw [Finset.sum_product]
      change (∑ _ : Bool, ∑ j ∈ Finset.range (n.val + 1), 1 / (j : ℝ)) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool,
        nsmul_eq_mul, Finset.sum_range_succ', harmonic]
      simp only [Nat.cast_ofNat, one_div, Nat.cast_zero, inv_zero, add_zero, Rat.cast_sum,
        Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := by linarith only [harmonic_le_one_add_log n.val, hn]

end
end LeanPractice.PathOverlap.Internal.LowTemperature
