module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Summability from a convolution kernel of mass less than one

The finite partial sums are bounded before any infinite sum of the unknown
sequence is used. These are ordinary analysis lemmas, not the walk-pinning
estimates which supply the recurrence and the small kernel mass.
-/

namespace LeanPractice.PathOverlap.Internal
open scoped BigOperators
public section

/-- A truncated nonnegative convolution is bounded by the product of truncations. -/
theorem sum_range_convolution_le (a q : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hq : ∀ n, 0 ≤ q n) (M : ℕ) :
    (∑ n ∈ Finset.range M, ∑ i ∈ Finset.range (n + 1), q i * a (n - i)) ≤
      (∑ i ∈ Finset.range M, q i) * (∑ j ∈ Finset.range M, a j) := by
  rw [Finset.sum_range_diag_flip M (fun i j => q i * a j), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le M i)) (fun j _ _ => ha j)) (hq i)

/-- Uniform bounds on all finite partial sums, without assuming summability of `a`. -/
theorem sum_range_le_of_defective_convolution (a b q : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hq : ∀ n, 0 ≤ q n)
    (hb_sum : Summable b) (hq_sum : Summable q) (hq_mass : (∑' n, q n) < 1)
    (hrec : ∀ n, a n ≤ b n + ∑ i ∈ Finset.range (n + 1), q i * a (n - i))
    (M : ℕ) :
    (∑ n ∈ Finset.range M, a n) ≤ (∑' n, b n) / (1 - ∑' n, q n) := by
  have hA : 0 ≤ ∑ n ∈ Finset.range M, a n := Finset.sum_nonneg (fun n _ => ha n)
  have h : (∑ n ∈ Finset.range M, a n) ≤
      (∑' n, b n) + (∑' n, q n) * (∑ n ∈ Finset.range M, a n) := by
    calc
      _ ≤ ∑ n ∈ Finset.range M,
          (b n + ∑ i ∈ Finset.range (n + 1), q i * a (n - i)) :=
        Finset.sum_le_sum (fun n _ => hrec n)
      _ = (∑ n ∈ Finset.range M, b n) +
          ∑ n ∈ Finset.range M, ∑ i ∈ Finset.range (n + 1), q i * a (n - i) :=
        Finset.sum_add_distrib
      _ ≤ (∑' n, b n) +
          (∑ i ∈ Finset.range M, q i) * (∑ n ∈ Finset.range M, a n) :=
        add_le_add (hb_sum.sum_le_tsum _ (fun n _ => hb n))
          (sum_range_convolution_le a q ha hq M)
      _ ≤ _ := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (hq_sum.sum_le_tsum _ (fun n _ => hq n)) hA)
  apply (le_div_iff₀ (sub_pos.mpr hq_mass)).2
  linarith only [h]

/-- A nonnegative renewal inequality with a summable source and kernel mass
strictly below one has a summable solution, with the geometric-series bound. -/
theorem summable_of_defective_convolution (a b q : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hq : ∀ n, 0 ≤ q n)
    (hb_sum : Summable b) (hq_sum : Summable q) (hq_mass : (∑' n, q n) < 1)
    (hrec : ∀ n, a n ≤ b n + ∑ i ∈ Finset.range (n + 1), q i * a (n - i)) :
    Summable a ∧ (∑' n, a n) ≤ (∑' n, b n) / (1 - ∑' n, q n) := by
  have hbound := sum_range_le_of_defective_convolution a b q ha hb hq hb_sum hq_sum hq_mass hrec
  exact ⟨summable_of_sum_range_le ha hbound, Real.tsum_le_of_sum_range_le ha hbound⟩

/-- Repeating each term a fixed finite number of times preserves summability. -/
theorem summable_nat_div_block (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (L : ℕ) (hL : 0 < L) (C : ℝ) (hC : 0 ≤ C)
    (hb_sum : Summable (fun m : ℕ => b (m + 1))) :
    Summable (fun n : ℕ => C * b (n / L + 1)) := by
  let : NeZero L := ⟨hL.ne'⟩
  have hp : Summable (fun p : ℕ × Fin L => C * b (p.1 + 1)) := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg hC (hb (p.1 + 1)))).2
    constructor
    · intro m
      exact (hasSum_fintype (fun _ : Fin L => C * b (m + 1))).summable
    · simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] using (hb_sum.mul_left C).mul_left (L : ℝ)
  have hs := (Nat.divModEquiv L).summable_iff.2 hp
  exact hs.congr (fun n => by rw [Function.comp_apply, Nat.divModEquiv_apply])

/-- A fixed bound from each time to the following block endpoint transfers
summability from the block endpoints to all natural times. -/
theorem summable_of_block_endpoint_bound (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (L : ℕ) (hL : 0 < L) (C : ℝ) (hC : 0 ≤ C)
    (hblocks : Summable (fun m : ℕ => a ((m + 1) * L)))
    (hbound : ∀ n, a n ≤ C * a ((n / L + 1) * L)) : Summable a := by
  have hs := summable_nat_div_block (fun m => a (m * L)) (fun m => ha (m * L))
    L hL C hC hblocks
  exact hs.of_nonneg_of_le ha hbound

end
end LeanPractice.PathOverlap.Internal
