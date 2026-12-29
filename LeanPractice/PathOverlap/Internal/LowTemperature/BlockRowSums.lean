module

public import LeanPractice.PathOverlap.Internal.LowTemperature.BlockPairSlices
public import LeanPractice.PathOverlap.Internal.LowTemperature.BlockTimeSums
import Mathlib.Tactic

/-! Finite summations used to control the matrix in Lacoin (4.7), arXiv:0901.0699v3. -/

open scoped Classical

namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

variable (n k : ℕ+) (a : LatticeSite 2) (r : ℕ)

theorem card_coarse_block_le (C₆ : ℝ) (h₆ : 1 ≤ C₆)
    (hr : (r : ℝ) ≤ C₆ * Real.sqrt (n.val : ℝ)) :
    ((coarseSpaceTimeBlock n k a r).card : ℝ) ≤
      (n.val : ℝ) * (9 * C₆ ^ 2 * (n.val : ℝ)) := by
  have hn : (1 : ℝ) ≤ (n.val : ℝ) := by exact_mod_cast n.pos
  have hR := one_le_mul_of_one_le_of_one_le h₆ (Real.one_le_sqrt.mpr hn)
  have hc := card_block_spatial_box_le a r _ hR hr
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc] at hc
  unfold coarseSpaceTimeBlock
  rw [Finset.card_product, card_block_times, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

/-- Using the larger lag bound n² also handles n = 2. -/
private theorem sum_dist_inv_all_scales (m : ℕ+) (hm : 1 < m.val)
    (i : ℕ+) (T : Finset ℕ+) (hT : ∀ j ∈ T, Nat.dist i.val j.val ≤ m.val) :
    (∑ j ∈ T, 1 / (Nat.dist i.val j.val : ℝ)) ≤ 8 * Real.log (m.val : ℝ) := by
  have h2 : (2 : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast (show 2 ≤ m.val from hm)
  have hh := (Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)).trans
    (Real.log_le_log (by norm_num) h2)
  have he : Real.log ((m * m).val : ℝ) = Real.log (m.val : ℝ) + Real.log (m.val : ℝ) := by
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  have hl : 1 ≤ Real.log ((m * m).val : ℝ) := by rw [he]; linarith
  have hs := sum_one_div_time_dist_le (m * m) hl i T (fun j hj =>
    (hT j hj).trans (Nat.le_mul_of_pos_left _ m.pos))
  rw [he] at hs
  linarith

/-- Project a selection to its distinct physical times. -/
theorem sum_block_dist_inv_le (hl : 1 < n.val)
    (p : ℕ+ × LatticeSite 2) (hp : p ∈ coarseSpaceTimeBlock n k a r)
    (T : Finset (ℕ+ × LatticeSite 2)) (hT : T ⊆ coarseSpaceTimeBlock n k a r)
    (hi : Set.InjOn Prod.fst (T : Set (ℕ+ × LatticeSite 2))) :
    T.card ≤ n.val ∧
      (∑ q ∈ T, 1 / (Nat.dist p.1.val q.1.val : ℝ)) ≤ 8 * Real.log (n.val : ℝ) := by
  have ht : T.image Prod.fst ⊆ Finset.Icc (Nat.succPNat ((k.val - 1) * n.val)) (k * n) := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_product.mp (hT hq)).1
  have hc := Finset.card_le_card ht
  rw [Finset.card_image_of_injOn hi, card_block_times] at hc
  have hd := sum_dist_inv_all_scales n hl p.1 (T.image Prod.fst) (fun _ hj =>
    time_dist_le_of_mem_block n k (Finset.mem_product.mp hp).1 (ht hj))
  rw [Finset.sum_image hi] at hd
  exact ⟨hc, hd⟩

/-- Sum the two spatial bounds over the block times, keeping the common denominator. -/
theorem pair_block_row_sums_le (hn : 1 < n.val) (C₆ C₇ : ℝ) (h₆ : 0 < C₆) (h₇ : 0 < C₇)
    (hC : 1 ≤ C₇)
    (p : ℕ+ × LatticeSite 2) (hp : p ∈ coarseSpaceTimeBlock n k a r) :
    let V := coarsePairCoefficient (d := 2) n hn C₆ C₇ h₆ h₇
    let D := 100 * C₆ * C₇ * (n.val : ℝ) * Real.sqrt (Real.log (n.val : ℝ))
    (∑ q ∈ coarseSpaceTimeBlock n k a r, V p q) ≤ (n.val : ℝ) * (9 * C₇ ^ 2 / D) ∧
    (∑ q ∈ coarseSpaceTimeBlock n k a r, (V p q) ^ 2) ≤
      9 * C₇ ^ 2 / D ^ 2 * (8 * Real.log (n.val : ℝ)) := by
  intro V D
  let I := Finset.Icc (Nat.succPNat ((k.val - 1) * n.val)) (k * n)
  let S := Finset.Icc (α := LatticeSite 2) (fun j => a j - (r : ℤ)) (fun j => a j + (r : ℤ))
  have h := fun j => pair_spatial_sums_le n hn C₆ C₇ h₆ h₇ hC p j S
  have htime := sum_dist_inv_all_scales n hn p.1 I (fun _ hj =>
    time_dist_le_of_mem_block n k (Finset.mem_product.mp hp).1 hj)
  unfold coarseSpaceTimeBlock
  rw [Finset.sum_product, Finset.sum_product]
  constructor
  · have hs := Finset.sum_le_sum (s := I) (fun j _ => (h j).1)
    rw [Finset.sum_const, nsmul_eq_mul, show I.card = n.val from card_block_times n k] at hs
    exact hs
  · have hs := Finset.sum_le_sum (s := I) (fun j _ => (h j).2)
    rw [← Finset.mul_sum] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left htime (by positivity))

end
end LeanPractice.PathOverlap.Internal.LowTemperature

