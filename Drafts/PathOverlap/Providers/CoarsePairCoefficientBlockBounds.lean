module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseSpaceTimeBlock
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarsePairCoefficient
import LeanPractice.PathOverlap.Internal.LowTemperature.BlockRowSums
import Mathlib.Tactic

/-! Deterministic bounds used in Lacoin, arXiv:0901.0699v3, (4.14) and
(4.57)–(4.59). The squared norm is for ordered pairs, as in (4.35). -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal
open LowTemperature
public section

private theorem block_constants (x y m s : ℝ)
    (hx : 1 ≤ x) (hy : 0 < y) (hm : 0 < m) (hs : 0 < s) :
    let D := 100 * x * y * m * s
    (m * (9 * x ^ 2 * m)) * (9 * y ^ 2 / D ^ 2 * (8 * s ^ 2)) ≤ 1 / 8 ∧
    1 / D * (8 * s ^ 2) ≤ s / (x * y * m) ∧
    m * (m * (9 * y ^ 2 / D)) ≤ y * m / (x * s) ∧
    s / (x * y * m) * (y * m / (x * s)) ≤ 1 := by
  have hx' := zero_lt_one.trans_le hx
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> nlinarith

theorem coarse_pair_coefficient_block_bounds : (
∀ (n k : ℕ+) (hn : 1 < n.val) (a : LatticeSite 2) (r : ℕ)
    (C₆ C₇ : ℝ) (h₆ : 1 ≤ C₆) (h₇ : 1 ≤ C₇)
    (_hr : (r : ℝ) ≤ C₆ * Real.sqrt (n.val : ℝ)),
  let B := coarseSpaceTimeBlock n k a r
  let V := fun p q : ↥B => coarsePairCoefficient n hn C₆ C₇
    (zero_lt_one.trans_le h₆) (zero_lt_one.trans_le h₇) p.val q.val
  (∑ p : ↥B, ∑ q : ↥B, (V p q) ^ 2) ≤ 1 / 8 ∧
  ∀ T : Finset ↥B, Set.InjOn (fun q : ↥B => q.val.1) (T : Set ↥B) →
    (∀ p : ↥B, (∑ q ∈ T, V p q) ≤
      Real.sqrt (Real.log (n.val : ℝ)) / (C₆ * C₇ * (n.val : ℝ))) ∧
    (∑ p : ↥B, ∑ q ∈ T, V p q) ≤
      C₇ * (n.val : ℝ) / (C₆ * Real.sqrt (Real.log (n.val : ℝ))) ∧
    (∑ p : ↥B, (∑ q ∈ T, V p q) ^ 2) ≤ 1
) := by
  intro n k hn a r C₆ C₇ h₆ h₇ hr B V
  have hn1 : (1 : ℝ) < (n.val : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans hn1
  have hl := Real.log_pos hn1
  have hs := Real.sqrt_pos.mpr hl
  have h6 := zero_lt_one.trans_le h₆
  have h7 := zero_lt_one.trans_le h₇
  let D := 100 * C₆ * C₇ * (n.val : ℝ) * Real.sqrt (Real.log (n.val : ℝ))
  have hD : 0 < D := by unfold D; positivity
  have hc := block_constants C₆ C₇ _ _ h₆ h7 hn0 hs
  dsimp only at hc
  rw [Real.sq_sqrt hl.le] at hc
  obtain ⟨hmat, hsingle, htotal, hprod⟩ := hc
  -- Move between the finite type of sites and the original product of intervals.
  have rows (p : ↥B) :
      (∑ q : ↥B, V p q) ≤ (n.val : ℝ) * (9 * C₇ ^ 2 / D) ∧
      (∑ q : ↥B, (V p q) ^ 2) ≤ 9 * C₇ ^ 2 / D ^ 2 * (8 * Real.log (n.val : ℝ)) := by
    let f := coarsePairCoefficient n hn C₆ C₇ h6 h7 p.val
    rw [Finset.sum_coe_sort B f, Finset.sum_coe_sort B (fun q => (f q) ^ 2)]
    exact pair_block_row_sums_le n k a r hn C₆ C₇ h6 h7 h₇ p.val p.property
  constructor
  · have hh := Finset.sum_le_sum (s := Finset.univ) (fun p _ => (rows p).2)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_right
      (card_coarse_block_le n k a r C₆ h₆ hr) (by positivity)).trans hmat)
  intro T hi
  let S := T.image (fun q : ↥B => q.val)
  have hS : S ⊆ B := by
    intro q hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    exact p.property
  have hsi : Set.InjOn Prod.fst (S : Set (ℕ+ × LatticeSite 2)) := by
    intro x hx y hy he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg Subtype.val (hi hp hq he)
  have hcard : T.card ≤ n.val := by
    have ht : T.image (fun p => p.val.1) ⊆
        Finset.Icc (Nat.succPNat ((k.val - 1) * n.val)) (k * n) := by
      intro i hi'
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hi'
      exact (Finset.mem_product.mp p.property).1
    have h := Finset.card_le_card ht
    rw [Finset.card_image_of_injOn hi, card_block_times] at h
    exact h
  have hpoint (p : ↥B) :
      (∑ q ∈ T, V p q) ≤ Real.sqrt (Real.log (n.val : ℝ)) / (C₆ * C₇ * (n.val : ℝ)) := by
    have h := (sum_block_dist_inv_le n k a r hn p p.property S hS hsi).2
    unfold S at h
    rw [Finset.sum_image Subtype.val_injective.injOn] at h
    have env := Finset.sum_le_sum (s := T)
      (fun q _ => pair_le_time_envelope n hn C₆ C₇ h6 h7 p.val q.val)
    rw [← Finset.mul_sum] at env
    exact env.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans hsingle)
  have hsum : (∑ p : ↥B, ∑ q ∈ T, V p q) ≤
      C₇ * (n.val : ℝ) / (C₆ * Real.sqrt (Real.log (n.val : ℝ))) := by
    rw [Finset.sum_comm]
    have ht (q : ↥B) : (∑ p : ↥B, V p q) ≤ (n.val : ℝ) * (9 * C₇ ^ 2 / D) := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) (rows q).1
      exact pair_symmetric n hn C₆ C₇ h6 h7 _ _
    have h := Finset.sum_le_sum (s := T) (fun q _ => ht q)
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have hT : (T.card : ℝ) ≤ (n.val : ℝ) := by exact_mod_cast hcard
    exact h.trans ((mul_le_mul_of_nonneg_right hT (by positivity)).trans htotal)
  refine ⟨hpoint, hsum, ?_⟩
  -- The square sum is bounded by the pointwise bound times the total.
  let M := Real.sqrt (Real.log (n.val : ℝ)) / (C₆ * C₇ * (n.val : ℝ))
  calc
    _ ≤ ∑ p : ↥B, M * (∑ q ∈ T, V p q) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hpoint p)
        (Finset.sum_nonneg fun q _ => pair_nonneg n hn C₆ C₇ h6 h7 p.val q.val)
    _ ≤ 1 := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum (show 0 ≤ M by unfold M; positivity)).trans hprod

end
end LeanPractice.PathOverlap.Internal

