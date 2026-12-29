-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.LiminfLimsup
import Drafts.PathOverlap.Providers.AveragingConditionalOverlap
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap

public section

/-- Averaging conditional overlap over a polymer path gives the expected interval overlap. -/
public theorem expectedIntervalOverlap_eq_sum_polymerPathProbability_mul_conditionalOverlap : (
∀ (d : ℕ) (hd : 0 < d) (β : ℝ≥0) (hβ : 0 < β)
  (ω : ℕ+ × LatticeSite d → ℝ)
  (N : ℕ) (hN : 0 < N)
  (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N),
  expectedIntervalOverlap (N := N) hd β ω a b ha hab hb =
    ∑ s : WalkSteps d N,
      polymerPathProbability hd β ω N s *
        conditionalOverlap hd β ω a b ha hab hb s
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.expectedIntervalOverlap_eq_sum_polymerPathProbability_mul_conditionalOverlap
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
