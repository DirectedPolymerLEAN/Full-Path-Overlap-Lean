-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.Revised.PathIntervalDisorderAverage
public import LeanPractice.PathOverlap.Frozen.Revised.ConditionalOverlap
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedDisorderWeight
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Drafts.PathOverlap.Providers.ObservableConditionalOverlap

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

theorem small_conditional_overlap_probability_polynomial_bound_of_path_observable : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ t : ℝ, 0 < t ∧
    Integrable (fun x : ℝ => Real.exp (t * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (β : AdmissibleTemperature ν),
  let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  let Y : ℝ → ℝ := normalizedDisorderWeight ν β₀ β.property.2
  ∀ (g : ℝ → ℝ) (hg : Measurable g)
    (hInt : Integrable (fun x : ℝ => (1 + Y x) * |g x|) ν),
  let m_g : ℝ := ∫ x, Y x * g x ∂ν
  ∀ (κ : ℝ) (hκ : 0 < κ),
  ∃ (a C : ℝ), a ∈ Ioo (0 : ℝ) 1 ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (_hIndep : iIndepFun ω P)
    (_hLaw : ∀ j, IdentDistrib (ω j) id P ν),
    (∀ (η₀ : ℝ), η₀ ∈ Ioc (0 : ℝ) 1 →
      Tendsto
        (fun N : ℕ+ => sSup {q : ℝ |
          ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
            η₀ * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧
            q = ∫ z, ∑ s : WalkSteps d N.val,
              polymerPathProbability hd β₀ (fun k => ω k z) N.val s *
                max (pathIntervalDisorderAverage hd
                  (fun k => g (ω k z)) i j hi hij hj s - m_g + κ) 0 ∂P})
        atTop (𝓝 (0 : ℝ))) →
    ∀ (η₀ : ℝ) (hη : η₀ ∈ Ioc (0 : ℝ) 1)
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
by exact LeanPractice.PathOverlap.Internal.small_conditional_overlap_probability_polynomial_bound_of_path_observable
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
