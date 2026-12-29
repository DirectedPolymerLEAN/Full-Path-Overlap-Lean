-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseSpaceTimeBlock
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarsePairCoefficient
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Drafts.PathOverlap.Providers.OriginalBlockQuadraticMoments

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
universe u
namespace LeanPractice.PathOverlap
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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.coarse_block_quadratic_original_moments
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
