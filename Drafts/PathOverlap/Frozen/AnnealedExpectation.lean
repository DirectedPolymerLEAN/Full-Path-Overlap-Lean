-- FROZEN_ANCHOR_PREFIX_BEGIN
module
import Drafts.PathOverlap.Providers.AnnealedExpectation

public import LeanPractice.PathOverlap.Frozen.Revised.AnnealedFreeEnergy
public import LeanPractice.PathOverlap.Frozen.Revised.PartitionFunction
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

open MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
universe u
namespace LeanPractice.PathOverlap
public section

theorem lintegral_partitionFunction_and_annealedFreeEnergy : (
∀ (d : ℕ) (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (β : ℝ≥0) (_hβ : 0 < β) (N : ℕ) (_hN : 0 < N),
  let EZ := ∫⁻ z, ENNReal.ofReal (partitionFunction hd β (fun j => ω j z) N) ∂P
  EZ = exponentialMoment ν β ^ N ∧
    (((N : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log EZ = annealedFreeEnergy ν β ∧
    ⊥ < annealedFreeEnergy ν β
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.lintegral_partitionFunction_and_annealedFreeEnergy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
