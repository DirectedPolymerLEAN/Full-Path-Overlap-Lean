-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.LiminfLimsup
import Drafts.PathOverlap.Providers.ConditionalOverlapComparison
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap

public section

/-- If an eligible interval has expected overlap at most δ, the polymer probability of some
eligible interval having conditional overlap at most 2δ is at least one half. -/
public theorem small_expected_interval_overlap_indicator_le_conditional_overlap_mass : (
∀ (d : ℕ) (hd : 0 < d) (β : ℝ≥0) (hβ : 0 < β)
  (ω : ℕ+ × LatticeSite d → ℝ)
  (N : ℕ+) (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1)
  (δ : ℝ) (hδ : 0 < δ),
  let A : Prop :=
    ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η * (N.val : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) ∧
      expectedIntervalOverlap (N := N.val) hd β ω a b ha hab hb ≤ δ
  let B (s : WalkSteps d N.val) : Prop :=
    ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η * (N.val : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) ∧
      conditionalOverlap hd β ω a b ha hab hb s ≤ 2 * δ
  (if A then (1 : ℝ) else 0) ≤
    2 * ∑ s : WalkSteps d N.val,
      if B s then polymerPathProbability hd β ω N.val s else 0
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.small_expected_interval_overlap_indicator_le_conditional_overlap_mass
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
