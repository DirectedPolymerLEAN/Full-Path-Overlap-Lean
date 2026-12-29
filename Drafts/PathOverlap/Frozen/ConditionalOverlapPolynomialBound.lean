-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergy
public import LeanPractice.PathOverlap.Frozen.Revised.ConditionalOverlap
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Drafts.PathOverlap.Providers.ConditionalOverlapPolynomialBound
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap

/-- Proposition 4.3. A power bound on the limiting upper probability of small conditional
overlap, uniform over intervals of length at least a fixed fraction of the horizon. -/
public theorem small_conditional_overlap_probability_polynomial_bound : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ t : ℝ, 0 < t ∧
    Integrable (fun x : ℝ => Real.exp (t * |x|)) ν)
  (d : ℕ) (hd : 0 < d)
  (β : AdmissibleTemperature ν)
  (hβ : β.val ∈ interior (integrableExpSet id ν))
  (hF : normalizedFreeEnergy hd ν hmean hsecond hexp β < 0),
  let β₀ : ℝ≥0 := ⟨β.val, le_of_lt β.property.1⟩
  ∃ (a C : ℝ), a ∈ Ioo (0 : ℝ) 1 ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (η₀ : ℝ) (hη : η₀ ∈ Ioc (0 : ℝ) 1)
    (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1),
  limsup
    (fun N : ℕ+ => sSup {q : ℝ |
      ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
        η₀ * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧
        q = ∫ z, ∑ s : WalkSteps d N.val,
          if conditionalOverlap hd β₀ (fun k => ω k z) i j hi hij hj s ≤ δ then
            polymerPathProbability hd β₀ (fun k => ω k z) N.val s
          else 0 ∂P})
    atTop ≤ C * δ ^ a
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.small_conditional_overlap_probability_polynomial_bound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
