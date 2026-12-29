-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Independence.Basic
import Drafts.PathOverlap.Providers.CountableWeightedSumLogIntegrability
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology
set_option linter.unusedVariables false
universe u v
namespace LeanPractice.PathOverlap

public section

/-- Lemma 3.5. The logarithm of the countable weighted sum is integrable. -/
public theorem weighted_sum_log_integrable_countable : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
  (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν)),
∀ (β : ℝ) (hβ : β ∈ Icc βmin βmax)
  (ι : Type v) [Countable ι]
  (π : ι → ℝ) (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : HasSum π (1 : ℝ))
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (Y : ι → Ω → ℝ)
  (hIndep : iIndepFun Y P)
  (hLaw : ∀ i, IdentDistrib (Y i)
    (fun x : ℝ => Real.exp (β * x - cgf id ν β)) P ν),
  let Z : Ω → ℝ := fun z => ∑' i, π i * Y i z
  Integrable (fun z => Real.log (Z z)) P
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.weighted_sum_log_integrable_countable
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
