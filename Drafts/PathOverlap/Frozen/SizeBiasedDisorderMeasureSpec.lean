-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.StrongDisorder.SizeBiasedDisorderMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import Drafts.PathOverlap.Providers.SizeBiasedDisorderMeasureSpec

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
universe u
namespace LeanPractice.PathOverlap
public section

theorem sizeBiasedDisorderMeasure_spec : (
∀ (d : ℕ) (hd : 0 < d)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ),
  let Q : Measure Ω := sizeBiasedDisorderMeasure hd ν β hExp P ω
    (fun j => (hLaw j).aemeasurable_fst) N
  IsProbabilityMeasure Q ∧
    ∀ A : Set Ω, MeasurableSet A →
      Q A = ENNReal.ofReal
        (∫ z in A, normalizedPartitionFunction hd ν β hExp
          (fun j => ω j z) N ∂P)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.sizeBiasedDisorderMeasure_spec
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
