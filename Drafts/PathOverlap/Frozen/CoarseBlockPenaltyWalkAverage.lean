-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseVisitedBlockSites
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarsePairCoefficient
public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt
public import LeanPractice.PathOverlap.Frozen.LowTemperature.FiniteEnvironmentTiltDensity
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseBlockPenalty
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

import Drafts.PathOverlap.Providers.CoarseBlockPenaltyWalkAverage

open scoped BigOperators Classical
open MeasureTheory ProbabilityTheory
universe u
namespace LeanPractice.PathOverlap
public section

theorem exists_near_zero_coarse_block_penalty_walk_average : (
∀ (δ : ℝ) (_hδ : 0 < δ),
  ∃ A : ℝ, ∃ hA : 1 ≤ A, ∃ B : ℝ, ∃ hB : 1 ≤ B,
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
        (_hmean : (∫ x : ℝ, x ∂ν) = 0) (_hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ => Real.exp (b * |x|)) ν),
      ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, 0 < β → β < ε →
        ∃ hExp : Integrable (fun x : ℝ => Real.exp (β * x)) ν,
        ∀ (K : ℝ) (_hK : 0 ≤ K) (C₆ C₇ : ℝ) (h₆ : A ≤ C₆) (h₇ : B ≤ C₇)
            (n k : ℕ+) (hn : 1 < n.val) (a x : LatticeSite 2)
            (_hx : ∀ j : Fin 2, |(x j : ℝ) - (a j : ℝ)| ≤ Real.sqrt (n.val : ℝ)),
          let r := ⌊C₆ * Real.sqrt (n.val : ℝ)⌋₊
          let D := coarseSpaceTimeBlock n k a r
          let V := fun p q : ↥D => coarsePairCoefficient n hn C₆ C₇
            (zero_lt_one.trans_le (hA.trans h₆)) (zero_lt_one.trans_le (hB.trans h₇)) p.val q.val
          let S := fun (s : WalkSteps 2 n.val) (i : ↥(Finset.Icc (1 : ℕ+) n)) =>
            x + walkPositionAt (by decide) s i.val.val (Finset.mem_Icc.mp i.property).2
          let T := fun s => coarseVisitedBlockSites n k a r (S s)
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
              (X : ↥D → Ω → ℝ) (_hi : iIndepFun X P)
              (_hLaw : ∀ p, IdentDistrib (X p) id P ν),
            let Q := fun s => P.withDensity (fun z => ENNReal.ofReal
              (finiteEnvironmentTiltDensity ν β hExp (T s) (fun p => X p z)))
            let U := fun z => ∑ p : ↥D, ∑ q : ↥D, V p q * X p z * X q z
            let weight := fun z => Real.exp (coarseBlockPenalty K (U z))
            (∀ s, IsProbabilityMeasure (Q s) ∧ Integrable weight (Q s) ∧
              (∫ z, weight z ∂(Q s)) ≤ 1) ∧
            (2 * Real.exp (K ^ 2) ≤ β ^ 2 * Real.sqrt (Real.log (n.val : ℝ)) / (800 * C₆ * C₇) →
              (∑ s : WalkSteps 2 n.val, ∫ z, weight z ∂(Q s)) / (4 : ℝ) ^ n.val ≤
                δ + Real.exp (-K) + 10 * Real.exp (-2 * K ^ 2))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.exists_near_zero_coarse_block_penalty_walk_average
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
