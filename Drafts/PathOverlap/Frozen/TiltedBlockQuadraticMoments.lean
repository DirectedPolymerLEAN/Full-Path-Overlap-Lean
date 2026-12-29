-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseSpaceTimeBlock
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarsePairCoefficient
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import LeanPractice.PathOverlap.Frozen.LowTemperature.FiniteEnvironmentTiltDensity
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.Tilted

import Drafts.PathOverlap.Providers.TiltedBlockQuadraticMoments

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
universe u
namespace LeanPractice.PathOverlap
public section

theorem exists_near_zero_coarse_block_quadratic_tilted_moments : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (_hmean : (∫ x : ℝ, x ∂ν) = 0) (_hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ => Real.exp (b * |x|)) ν),
  ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, 0 ≤ β → β < ε →
    ∃ hExp : Integrable (fun x : ℝ => Real.exp (β * x)) ν,
    let ρ := ν.tilted (fun x : ℝ => β * x)
    let m := ∫ x : ℝ, x ∂ρ
    MemLp (fun x : ℝ => x) 2 ρ ∧
    ∀ (n k : ℕ+) (hn : 1 < n.val) (a : LatticeSite 2) (r : ℕ)
        (C₆ C₇ : ℝ) (h₆ : 1 ≤ C₆) (h₇ : 1 ≤ C₇)
        (_hr : (r : ℝ) ≤ C₆ * Real.sqrt (n.val : ℝ)),
      let B := coarseSpaceTimeBlock n k a r
      let V := fun p q : ↥B => coarsePairCoefficient n hn C₆ C₇
        (zero_lt_one.trans_le h₆) (zero_lt_one.trans_le h₇) p.val q.val
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ↥B → Ω → ℝ) (_hi : iIndepFun X P)
          (_hLaw : ∀ p, IdentDistrib (X p) id P ν)
          (T : Finset ↥B) (_hT : Set.InjOn (fun p : ↥B => p.val.1) (T : Set ↥B)),
        let Q := P.withDensity (fun z => ENNReal.ofReal
          (finiteEnvironmentTiltDensity ν β hExp T (fun p => X p z)))
        let U := fun z => ∑ p : ↥B, ∑ q : ↥B, V p q * X p z * X q z
        let S := ∑ p ∈ T, ∑ q ∈ T, V p q
        IsProbabilityMeasure Q ∧ MemLp U 2 Q ∧ Integrable U Q ∧
          (∫ z, U z ∂Q) = m ^ 2 * S ∧
          β ^ 2 / 4 * S ≤ (∫ z, U z ∂Q) ∧
          variance U Q ≤ 1 + 32 * β ^ 2 ∧ 1 + 32 * β ^ 2 ≤ 10
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.exists_near_zero_coarse_block_quadratic_tilted_moments
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
