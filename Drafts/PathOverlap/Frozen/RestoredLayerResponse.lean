-- FROZEN_ANCHOR_PREFIX_BEGIN
module
import Drafts.PathOverlap.Providers.RestoredLayerResponse
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Order.LeftRightNhds
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u v
namespace LeanPractice.PathOverlap
public section

theorem restored_layer_cost_and_log_loss_le_response : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (_hmean : (∫ x, x ∂ν) = 0)
  (_hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (_hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (βmin βmax : ℝ) (_hmin : 0 < βmin) (_hmax : βmin ≤ βmax)
  (_hfin : βmax ∈ integrableExpSet id ν),
  ∃ C : ℝ, 0 < C ∧
    ∀ (β : ℝ) (_hβ : β ∈ Icc βmin βmax)
      (_hint : β ∈ interior (integrableExpSet id ν))
      (ι : Type v) [Fintype ι]
      (π : ι → ℝ) (_hπ : ∀ i, 0 ≤ π i) (_hsum : ∑ i, π i = 1)
      (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : ι → Ω → ℝ) (_hind : iIndepFun ω P)
      (_hlaw : ∀ i, IdentDistrib (ω i) id P ν),
    let X : ι → Ω → ℝ := fun i z => π i * Real.exp (β * ω i z - cgf id ν β)
    let Z : Ω → ℝ := fun z => ∑ i, X i z
    let Q : ι → Ω → ℝ := fun i z => X i z / Z z
    let B : ℝ := ∑ i, ∫ z, (X i z) ^ 2 / (1 + X i z) ∂P
    let L : Ω → ℝ := fun z => ∑ i, (deriv (cgf id ν) β - ω i z) * Q i z
    (∀ z, 0 < Z z) ∧
    (∀ i, Integrable (fun z => (X i z) ^ 2 / (1 + X i z)) P) ∧
    Integrable (fun z => Real.log (Z z)) P ∧ Integrable L P ∧
    B ≤ C * (∫ z, L z ∂P) ∧
    -(∫ z, Real.log (Z z) ∂P) ≤ C * (∫ z, L z ∂P)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.restored_layer_cost_and_log_loss_le_response
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
