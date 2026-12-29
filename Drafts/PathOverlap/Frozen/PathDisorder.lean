-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.IntervalDisorder
import Drafts.PathOverlap.Providers.PathDisorder
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap

public theorem path_interval_disorder_upper_and_concentration : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (β : AdmissibleTemperature ν)
  (hβ : β.val ∈ interior (integrableExpSet id ν))
  (η₀ : ℝ) (hη₀ : η₀ ∈ Ioc (0 : ℝ) 1)
  (ε : ℝ) (hε : 0 < ε),
  let f : AdmissibleTemperature ν → ℝ :=
    originalFreeEnergy hd ν hmean hsecond hexp
  let r : ℝ := originalFreeEnergyRightDerivative hd ν hmean hsecond hexp β hβ
  Tendsto
    (fun N : ℕ+ => sSup {q : ℝ |
      ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
        η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧
        q = ∫ z, ∑ s : WalkSteps d N.val,
          polymerPathProbability hd (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0)
            (fun j => ω j z) N.val s *
          max (pathIntervalDisorderAverage hd (fun j => ω j z) a b ha hab hb s
            - r - ε) 0 ∂P})
    atTop (𝓝 (0 : ℝ)) ∧
  ∀ f' : ℝ,
    Tendsto
        (fun t : AdmissibleTemperature ν =>
          (f t - f β) / (t.val - β.val))
        (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[≠] β.val))
        (𝓝 f') →
    Tendsto
      (fun N : ℕ+ => sSup {q : ℝ |
        ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
          η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧
          q = ∫ z, ∑ s : WalkSteps d N.val,
            if ε < |pathIntervalDisorderAverage hd (fun j => ω j z) a b ha hab hb s
                - f'| then
              polymerPathProbability hd (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0)
                (fun j => ω j z) N.val s
            else 0 ∂P})
      atTop (𝓝 (0 : ℝ))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.path_interval_disorder_upper_and_concentration
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
