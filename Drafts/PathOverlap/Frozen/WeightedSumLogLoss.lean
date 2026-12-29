-- FROZEN_ANCHOR_PREFIX_BEGIN
module
import Drafts.PathOverlap.Providers.WeightedSumLogLoss
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Order.LeftRightNhds
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u v
namespace LeanPractice.PathOverlap
public section

theorem weighted_sum_log_loss_le_truncated_quadratic : (
∀ (K : ℝ)
  (ι : Type v) [Countable ι]
  (π : ι → ℝ) (_hπ : ∀ i, 0 ≤ π i) (_hsum : HasSum π (1 : ℝ))
  (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (Y : ι → Ω → ℝ) (_hind : iIndepFun Y P)
  (_hpos : ∀ i, ∀ᵐ z ∂P, 0 < Y i z)
  (_hint : ∀ i, Integrable (Y i) P)
  (_hmean : ∀ i, (∫ z, Y i z ∂P) = 1)
  (_hlog : ∀ i, Integrable (fun z => max 0 (-Real.log (Y i z))) P)
  (_hbound : ∀ i, (∫ z, max 0 (-Real.log (Y i z)) ∂P) ≤ K),
  let X : ι → Ω → ℝ := fun i z => π i * Y i z
  let Z : Ω → ℝ := fun z => ∑' i, X i z
  let cost : ι → ℝ := fun i => ∫ z, (X i z) ^ 2 / (1 + X i z) ∂P
  (∀ᵐ z ∂P, Summable (fun i => X i z) ∧ 0 < Z z) ∧
  (∀ i, Integrable (fun z => (X i z) ^ 2 / (1 + X i z)) P) ∧
  Summable cost ∧ Integrable (fun z => Real.log (Z z)) P ∧
  0 ≤ -(∫ z, Real.log (Z z) ∂P) ∧
  -(∫ z, Real.log (Z z) ∂P) ≤ (6 + 76 * K) * ∑' i, cost i
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.weighted_sum_log_loss_le_truncated_quadratic
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
