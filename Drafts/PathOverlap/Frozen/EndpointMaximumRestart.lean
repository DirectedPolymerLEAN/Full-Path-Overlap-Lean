-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
public import LeanPractice.PathOverlap.PartitionMaxima
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Drafts.PathOverlap.Providers.EndpointMaximumRestart

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

theorem endpoint_max_tail_restart : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (d : ℕ) (hd : 0 < d) (β : ℝ≥0)
  (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
  (v : ℝ) (hv : 1 < v) (L : ℕ+) (p : ℝ≥0∞)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P)
  (_hLaw : ∀ j, IdentDistrib (ω j) id P ν),
  p ≤ P {z | v < normalizedPointToPointPartitionFunctionMax hd ν β hExp
    (fun j => ω j z) L.val} →
  ∀ k : ℕ+,
    p ^ k.val ≤
      P {z | v ^ k.val < normalizedPointToPointPartitionFunctionMax hd ν β hExp
        (fun j => ω j z) (k.val * L.val)}
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.endpoint_max_tail_restart
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
