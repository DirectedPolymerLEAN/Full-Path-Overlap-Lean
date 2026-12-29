module

public import Drafts.PathOverlap.Frozen.StrictFreeEnergyDerivativeGap
public import LeanPractice.PathOverlap.Frozen.Revised.OriginalFreeEnergyRightDerivativeSpec
public import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.Ring

/-! The exponential-tilt mean and the named strict derivative gap used in Section 4.3. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem integrable_exponential_weighted_disorder (ν : Measure ℝ)
    {β : ℝ} (hβ : β ∈ interior (integrableExpSet id ν))
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun x : ℝ => Real.exp (t * |x|)) ν) :
    Integrable (fun x : ℝ => (1 + Real.exp (β * x)) * |x|) ν := by
  have hi := (integrable_disorder_id hexp).abs
  have he := (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hβ 1).abs
  refine (hi.add he).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, id_eq, pow_one, abs_mul, abs_of_pos (Real.exp_pos _)]
  ring

theorem exponential_weighted_disorder_mean (ν : Measure ℝ)
    {β : ℝ} (hβ : β ∈ interior (integrableExpSet id ν)) :
    (∫ x, Real.exp (β * x) * x ∂ν) / (∫ x, Real.exp (β * x) ∂ν) =
      deriv (cgf id ν) β := by
  rw [deriv_cgf hβ]
  simp only [mgf, id_eq, mul_comm]

theorem strict_named_free_energy_derivative_gap (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun x : ℝ => Real.exp (t * |x|)) ν)
    (d : ℕ) (hd : 0 < d) (β : AdmissibleTemperature ν)
    (hβ : β.val ∈ interior (integrableExpSet id ν))
    (hF : normalizedFreeEnergy hd ν hmean hsecond hexp β < 0) :
    0 < deriv (cgf id ν) β.val -
      originalFreeEnergyRightDerivative hd ν hmean hsecond hexp β hβ := by
  obtain ⟨slopes, hs, _⟩ := LeanPractice.PathOverlap.strict_free_energy_derivative_gap
    ν hmean hsecond hexp d hd β hβ hF
  have hnamed := (LeanPractice.PathOverlap.originalFreeEnergyRightDerivative_spec
    ν hmean hsecond hexp d hd β hβ slopes.1).mp hs.1
  rw [← hnamed, hs.2.2.1]
  exact hs.2.2.2

end
end LeanPractice.PathOverlap.Internal
