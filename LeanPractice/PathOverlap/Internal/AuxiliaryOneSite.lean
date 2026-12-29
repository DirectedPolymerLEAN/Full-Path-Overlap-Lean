module

public import LeanPractice.PathOverlap.AuxiliaryDefinitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Basic scalar bounds and genuine normalized expectations for the bounded perturbation. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal
public section

theorem boundedDisorderObservable_denominator_pos (x : ℝ) : 0 < 1 + |x| := by positivity

theorem abs_boundedDisorderObservable_le_one (x : ℝ) : |boundedDisorderObservable x| ≤ 1 := by
  unfold boundedDisorderObservable
  rw [abs_div, abs_of_pos (boundedDisorderObservable_denominator_pos x)]
  exact (div_le_one (boundedDisorderObservable_denominator_pos x)).2 (by linarith [abs_nonneg x])

theorem continuous_boundedDisorderObservable : Continuous boundedDisorderObservable := by
  exact continuous_id.div (continuous_const.add continuous_abs)
    (fun x => (boundedDisorderObservable_denominator_pos x).ne')

theorem mul_boundedDisorderObservable_le_abs (t x : ℝ) :
    t * boundedDisorderObservable x ≤ |t| := by
  calc
    t * boundedDisorderObservable x ≤ |t * boundedDisorderObservable x| := le_abs_self _
    _ = |t| * |boundedDisorderObservable x| := abs_mul _ _
    _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left (abs_boundedDisorderObservable_le_one x) (abs_nonneg t)
    _ = |t| := mul_one _

theorem integrable_auxiliary_exponential (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (t : ℝ) :
    Integrable (fun x => Real.exp (β.val * x + t * boundedDisorderObservable x)) ν := by
  have hc : Continuous (fun x : ℝ => Real.exp (β.val * x + t * boundedDisorderObservable x)) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).add (continuous_const.mul continuous_boundedDisorderObservable))
  have base : Integrable (fun x : ℝ => Real.exp (β.val * x)) ν := β.property.2
  apply (base.const_mul (Real.exp |t|)).mono' hc.measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    calc
      ‖Real.exp (β.val * x + t * boundedDisorderObservable x)‖ =
          Real.exp (β.val * x + t * boundedDisorderObservable x) :=
        Real.norm_of_nonneg (Real.exp_pos _).le
      _ ≤ Real.exp (β.val * x + |t|) :=
        Real.exp_le_exp.mpr (by linarith [mul_boundedDisorderObservable_le_abs t x])
      _ = Real.exp |t| * Real.exp (β.val * x) := by rw [Real.exp_add]; ring

theorem integral_auxiliary_exponential_pos (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (t : ℝ) :
    0 < ∫ x, Real.exp (β.val * x + t * boundedDisorderObservable x) ∂ν :=
  integral_exp_pos (integrable_auxiliary_exponential ν β t)

theorem exp_auxiliaryAnnealedFreeEnergy (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (t : ℝ) :
    Real.exp (auxiliaryAnnealedFreeEnergy ν β t) =
      ∫ x, Real.exp (β.val * x + t * boundedDisorderObservable x) ∂ν :=
  Real.exp_log (integral_auxiliary_exponential_pos ν β t)

theorem auxiliaryNormalizedWeight_pos (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (t x : ℝ) :
    0 < auxiliaryNormalizedWeight ν β t x := Real.exp_pos _

theorem integrable_auxiliaryNormalizedWeight (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (t : ℝ) :
    Integrable (auxiliaryNormalizedWeight ν β t) ν := by
  change Integrable (fun x => Real.exp (β.val * x + t * boundedDisorderObservable x - auxiliaryAnnealedFreeEnergy ν β t)) ν
  simp only [Real.exp_sub]
  exact (integrable_auxiliary_exponential ν β t).div_const _

theorem integral_auxiliaryNormalizedWeight (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (t : ℝ) :
    (∫ x, auxiliaryNormalizedWeight ν β t x ∂ν) = 1 := by
  simp only [auxiliaryNormalizedWeight, Real.exp_sub]
  rw [integral_div, exp_auxiliaryAnnealedFreeEnergy]
  exact div_self (integral_auxiliary_exponential_pos ν β t).ne'

theorem auxiliaryAnnealedFreeEnergy_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) :
    auxiliaryAnnealedFreeEnergy ν β 0 = cgf id ν β.val := by
  simp [auxiliaryAnnealedFreeEnergy, cgf, mgf]

theorem auxiliaryNormalizedWeight_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (x : ℝ) :
    auxiliaryNormalizedWeight ν β 0 x = Real.exp (β.val * x - cgf id ν β.val) := by
  simp only [auxiliaryNormalizedWeight, zero_mul, add_zero, auxiliaryAnnealedFreeEnergy_zero]

theorem abs_mul_auxiliaryNormalizedWeight_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t x : ℝ) :
    |boundedDisorderObservable x * auxiliaryNormalizedWeight ν β t x| ≤
      auxiliaryNormalizedWeight ν β t x := by
  rw [abs_mul, abs_of_pos (auxiliaryNormalizedWeight_pos ν β t x)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (abs_boundedDisorderObservable_le_one x) (auxiliaryNormalizedWeight_pos ν β t x).le

theorem integrable_boundedDisorderObservable_mul_auxiliaryNormalizedWeight
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t : ℝ) :
    Integrable (fun x => boundedDisorderObservable x * auxiliaryNormalizedWeight ν β t x) ν := by
  have hY := integrable_auxiliaryNormalizedWeight ν β t
  have hm : AEStronglyMeasurable
      (fun x => boundedDisorderObservable x * auxiliaryNormalizedWeight ν β t x) ν :=
    continuous_boundedDisorderObservable.measurable.aestronglyMeasurable.mul hY.aestronglyMeasurable
  apply hY.mono' hm
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using abs_mul_auxiliaryNormalizedWeight_le ν β t x

theorem abs_integral_boundedDisorderObservable_mul_auxiliaryNormalizedWeight_le_one
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t : ℝ) :
    |∫ x, boundedDisorderObservable x * auxiliaryNormalizedWeight ν β t x ∂ν| ≤ 1 := by
  calc
    _ ≤ ∫ x, |boundedDisorderObservable x * auxiliaryNormalizedWeight ν β t x| ∂ν :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x, auxiliaryNormalizedWeight ν β t x ∂ν :=
      integral_mono (integrable_boundedDisorderObservable_mul_auxiliaryNormalizedWeight ν β t).abs
        (integrable_auxiliaryNormalizedWeight ν β t) (abs_mul_auxiliaryNormalizedWeight_le ν β t)
    _ = 1 := integral_auxiliaryNormalizedWeight ν β t

end
end LeanPractice.PathOverlap.Internal
