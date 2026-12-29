module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Deterministic variance caps at a finite reveal horizon. -/
open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

@[expose] noncomputable def finiteVarianceSum (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, b i

@[expose] noncomputable def cappedVarianceSum (b : ℕ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, if finiteVarianceSum b (i + 1) ≤ a then b i else 0

theorem finiteVarianceSum_zero (b : ℕ → ℝ) : finiteVarianceSum b 0 = 0 := by
  simp only [finiteVarianceSum, Finset.range_zero, Finset.sum_empty]

theorem finiteVarianceSum_succ (b : ℕ → ℝ) (n : ℕ) :
    finiteVarianceSum b (n + 1) = finiteVarianceSum b n + b n := by
  exact Finset.sum_range_succ b n

theorem finiteVarianceSum_nonneg (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (n : ℕ) :
    0 ≤ finiteVarianceSum b n := Finset.sum_nonneg (fun i _ => hb i)

theorem finiteVarianceSum_mono (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) :
    Monotone (finiteVarianceSum b) := by
  intro m n hmn
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) (fun i _ _ => hb i)

theorem cappedVarianceSum_zero (b : ℕ → ℝ) (a : ℝ) : cappedVarianceSum b a 0 = 0 := by
  simp only [cappedVarianceSum, Finset.range_zero, Finset.sum_empty]

theorem cappedVarianceSum_succ (b : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    cappedVarianceSum b a (n + 1) = cappedVarianceSum b a n +
      if finiteVarianceSum b (n + 1) ≤ a then b n else 0 := by
  exact Finset.sum_range_succ _ n

theorem cappedVarianceSum_nonneg (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (a : ℝ) (n : ℕ) :
    0 ≤ cappedVarianceSum b a n := by
  exact Finset.sum_nonneg (fun i _ => by split_ifs; exact hb i; exact le_rfl)

theorem cappedVarianceSum_le (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    cappedVarianceSum b a n ≤ min (finiteVarianceSum b n) a := by
  have hB (k : ℕ) : cappedVarianceSum b a k ≤ finiteVarianceSum b k := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> simp only [le_refl, hb]
  apply le_min (hB n)
  induction n with
  | zero => simpa only [cappedVarianceSum_zero] using ha
  | succ n ih =>
    rw [cappedVarianceSum_succ]
    split_ifs with h
    · exact (add_le_add (hB n) (le_refl (b n))).trans ((finiteVarianceSum_succ b n).symm.le.trans h)
    · simpa only [add_zero] using ih

theorem cappedVarianceSum_eq_of_le (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (a : ℝ) (n : ℕ) (hn : finiteVarianceSum b n ≤ a) :
    cappedVarianceSum b a n = finiteVarianceSum b n := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := (finiteVarianceSum_mono b hb (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans hn
  simp only [h, ↓reduceIte]

end
end LeanPractice.PathOverlap.Internal
