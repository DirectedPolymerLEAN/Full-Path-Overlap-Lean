-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.StrongDisorder.SizeBiasedPathDisorderMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import Drafts.PathOverlap.Providers.SizeBiasedPathDisorderMarginal

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal
universe u
namespace LeanPractice.PathOverlap
public section

theorem sizeBiasedPathDisorderMeasure_map_snd : (
∀ (d : ℕ) (hd : 0 < d)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
  (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, AEMeasurable (ω j) P) (N : ℕ),
  Measure.map Prod.snd
      (sizeBiasedPathDisorderMeasure hd ν β hExp P ω hMeas N) =
    sizeBiasedDisorderMeasure hd ν β hExp P ω hMeas N
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.sizeBiasedPathDisorderMeasure_map_snd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
