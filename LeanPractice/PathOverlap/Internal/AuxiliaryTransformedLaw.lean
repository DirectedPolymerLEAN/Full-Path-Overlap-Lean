module

public import LeanPractice.PathOverlap.Internal.AuxiliaryOneSite
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual image law of the transformed site variable, including constant laws. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem continuous_auxiliary_site_energy (b t : ℝ) :
    Continuous (fun x => b * x + t * boundedDisorderObservable x) :=
  (continuous_const.mul continuous_id).add
    (continuous_const.mul continuous_boundedDisorderObservable)

theorem identDistrib_comp_common_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ν : Measure ℝ) (X : Ω → ℝ)
    (hX : IdentDistrib X id P ν) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    IdentDistrib (φ ∘ X) id P (ν.map φ) := by
  have hbase : IdentDistrib φ id ν (ν.map φ) :=
    ⟨hφ.aemeasurable, aemeasurable_id, by rw [Measure.map_id]⟩
  exact (hX.comp hφ).trans hbase

theorem abs_auxiliary_site_energy_le (b : ℝ≥0) (t x : ℝ) :
    |(b : ℝ) * x + t * boundedDisorderObservable x| ≤ (b : ℝ) * |x| + |t| := by
  calc
    _ ≤ |(b : ℝ) * x| + |t * boundedDisorderObservable x| := abs_add_le _ _
    _ = (b : ℝ) * |x| + |t| * |boundedDisorderObservable x| := by
      rw [abs_mul, abs_of_nonneg b.coe_nonneg, abs_mul]
    _ ≤ (b : ℝ) * |x| + |t| * 1 := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (abs_boundedDisorderObservable_le_one x) (abs_nonneg t))
    _ = _ := by rw [mul_one]

theorem integrable_exp_abs_auxiliary_site_energy
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (b : ℝ≥0) (t : ℝ) :
    ∃ c : ℝ, 0 < c ∧ Integrable
      (fun x => Real.exp (c * |(b : ℝ) * x + t * boundedDisorderObservable x|)) ν := by
  obtain ⟨a, ha, he⟩ := hexp
  have hden : 0 < (b : ℝ) + 1 := by linarith only [b.coe_nonneg]
  let c : ℝ := a / ((b : ℝ) + 1)
  have hc : 0 < c := div_pos ha hden
  have hca : c * ((b : ℝ) + 1) = a := div_mul_cancel₀ a hden.ne'
  have hcb : c * (b : ℝ) ≤ a := by nlinarith only [hca, hc]
  refine ⟨c, hc, ?_⟩
  have hm : AEStronglyMeasurable (fun x =>
      Real.exp (c * |(b : ℝ) * x + t * boundedDisorderObservable x|)) ν :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_auxiliary_site_energy (b : ℝ) t).abs)).measurable.aestronglyMeasurable
  apply (he.const_mul (Real.exp (c * |t|))).mono' hm
  exact Eventually.of_forall fun x => by
    change ‖Real.exp (c * |(b : ℝ) * x + t * boundedDisorderObservable x|)‖ ≤
      Real.exp (c * |t|) * Real.exp (a * |x|)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ c * ((b : ℝ) * |x| + |t|) :=
        mul_le_mul_of_nonneg_left (abs_auxiliary_site_energy_le b t x) hc.le
      _ = (c * (b : ℝ)) * |x| + c * |t| := by ring
      _ ≤ a * |x| + c * |t| :=
        add_le_add (mul_le_mul_of_nonneg_right hcb (abs_nonneg x)) le_rfl
      _ = _ := add_comm _ _

theorem auxiliary_image_law_exponential_moment
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (b : ℝ≥0) (t : ℝ) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun y : ℝ => Real.exp (c * |y|))
      (ν.map (fun x => (b : ℝ) * x + t * boundedDisorderObservable x)) := by
  obtain ⟨c, hc, hi⟩ := integrable_exp_abs_auxiliary_site_energy ν hexp b t
  refine ⟨c, hc, ?_⟩
  apply (integrable_map_measure
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).measurable.aestronglyMeasurable
    (continuous_auxiliary_site_energy (b : ℝ) t).measurable.aemeasurable).2
  exact hi

theorem auxiliary_image_law_one_mem_integrableExpSet
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t : ℝ) :
    (1 : ℝ) ∈ integrableExpSet id
      (ν.map (fun x => β.val * x + t * boundedDisorderObservable x)) := by
  change Integrable (fun y : ℝ => Real.exp (1 * id y))
    (ν.map (fun x => β.val * x + t * boundedDisorderObservable x))
  simp only [one_mul, id_eq]
  apply (integrable_map_measure Real.continuous_exp.measurable.aestronglyMeasurable
    (continuous_auxiliary_site_energy β.val t).measurable.aemeasurable).2
  exact integrable_auxiliary_exponential ν β t

theorem cgf_auxiliary_image_law_one
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t : ℝ) :
    cgf id (ν.map (fun x => β.val * x + t * boundedDisorderObservable x)) 1 =
      auxiliaryAnnealedFreeEnergy ν β t := by
  simp only [cgf, mgf, id_eq, one_mul, auxiliaryAnnealedFreeEnergy]
  rw [integral_map (continuous_auxiliary_site_energy β.val t).measurable.aemeasurable
    Real.continuous_exp.measurable.aestronglyMeasurable]

end
end LeanPractice.PathOverlap.Internal
