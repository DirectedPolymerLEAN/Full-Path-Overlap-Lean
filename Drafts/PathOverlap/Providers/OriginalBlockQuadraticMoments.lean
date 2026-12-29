module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseSpaceTimeBlock
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarsePairCoefficient
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Drafts.PathOverlap.Frozen.CoarsePairCoefficientBlockBounds
import LeanPractice.PathOverlap.Internal.LowTemperature.FiniteQuadraticMoments
import LeanPractice.PathOverlap.Internal.LowTemperature.BlockPairSlices
import Mathlib.Tactic.NormNum

/-! Original-law moments of Lacoin's ordered block statistic, arXiv:0901.0699v3,
(4.35) and (4.38). Both pairings contribute to the exact second moment. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
universe u
namespace LeanPractice.PathOverlap.Internal
open LowTemperature
public section

theorem coarse_block_quadratic_original_moments : (
∀ (n k : ℕ+) (hn : 1 < n.val) (a : LatticeSite 2) (r : ℕ)
    (C₆ C₇ : ℝ) (h₆ : 1 ≤ C₆) (h₇ : 1 ≤ C₇)
    (_hr : (r : ℝ) ≤ C₆ * Real.sqrt (n.val : ℝ)),
  let B := coarseSpaceTimeBlock n k a r
  let V := fun p q : ↥B => coarsePairCoefficient n hn C₆ C₇
    (zero_lt_one.trans_le h₆) (zero_lt_one.trans_le h₇) p.val q.val
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ↥B → Ω → ℝ) (_hi : iIndepFun X P)
      (_hL2 : ∀ p, MemLp (X p) 2 P)
      (_hmean : ∀ p, (∫ z, X p z ∂P) = 0)
      (_hsecond : ∀ p, (∫ z, (X p z) ^ 2 ∂P) ≤ 1),
    let U := fun z => ∑ p : ↥B, ∑ q : ↥B, V p q * X p z * X q z
    MemLp U 2 P ∧ Integrable U P ∧ (∫ z, U z ∂P) = 0 ∧
      variance U P = 2 * ∑ p : ↥B, ∑ q : ↥B,
        (V p q) ^ 2 * (∫ z, (X p z) ^ 2 ∂P) * (∫ z, (X q z) ^ 2 ∂P) ∧
      variance U P ≤ 1 / 4
) := by
  intro n k hn a r C₆ C₇ h₆ h₇ hr B V Ω _ P _ X hi hLp hm hs U
  have hp := zero_lt_one.trans_le h₆
  have hq := zero_lt_one.trans_le h₇
  have hdiag (p : ↥B) : V p p = 0 :=
    pair_eq_zero_of_time_eq n hn C₆ C₇ hp hq p.val p.val rfl
  have hsym (p q : ↥B) : V p q = V q p :=
    pair_symmetric n hn C₆ C₇ hp hq p.val q.val
  have hU : finiteQuadraticForm V X = U := funext (finiteQuadraticForm_eq_double_sum V X)
  rw [← hU]
  have h2 := finiteQuadraticForm_memLp_two hi hLp V hdiag
  have h0 := finiteQuadraticForm_integral_zero hi hLp hm V hdiag
  have hvar : variance (finiteQuadraticForm V X) P =
      2 * ∑ p : ↥B, ∑ q : ↥B,
        (V p q) ^ 2 * (∫ z, (X p z) ^ 2 ∂P) * (∫ z, (X q z) ^ 2 ∂P) := by
    rw [variance_eq_integral h2.aemeasurable, h0]
    simp only [sub_zero]
    exact finiteQuadraticForm_second_moment hi hLp hm V hdiag hsym
  refine ⟨h2, h2.integrable (by norm_num), h0, hvar, ?_⟩
  rw [hvar]
  have hcoeff : (∑ p : ↥B, ∑ q : ↥B, (V p q) ^ 2) ≤ 1 / 8 :=
    (coarse_pair_coefficient_block_bounds n k hn a r C₆ C₇ h₆ h₇ hr).1
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ hcoeff) (by norm_num)) (by norm_num)
  refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
  have hnnp : 0 ≤ ∫ z, (X p z) ^ 2 ∂P := integral_nonneg fun z => sq_nonneg _
  exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hnnp) (hs q)).trans
    (mul_le_of_le_one_right (sq_nonneg _) (hs p))

end
end LeanPractice.PathOverlap.Internal
