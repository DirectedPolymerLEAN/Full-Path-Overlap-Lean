module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Higher moments, uniform integrability and the mean-one obstruction to convergence to zero.

Codex adapted an earlier draft of this proof in the same project. The restriction-measure
argument follows Mathlib's `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`; the fixed
DirectedPolymer `CollisionSecondMoments/UniformIntegrability.lean` informed its
L2 special case. This module proves the real-exponent version directly from
Mathlib rather than importing a new polymer premise. See docs/SOURCES.md.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace LeanPractice.PathOverlap.Internal
public section

/-- Ordinary implementation helper for the later martingale argument.
This follows the restriction-measure Lp estimate in Mathlib; the fixed private
library's L2 helper supplies the special case q=2. No polymer theorem is assumed. -/
theorem uniformIntegrable_of_higher_eLpNorm_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℕ → Ω → ℝ) (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (q : ℝ) (hq : 1 < q) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hbound : ∀ n, eLpNorm (f n) (ENNReal.ofReal q) P ≤ C) :
    UniformIntegrable f 1 P := by
  have hq0 : 0 ≤ q := le_of_lt (zero_lt_one.trans hq)
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le
  have hδ : 0 < 1 - q⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  constructor
  · change Tendsto _ (𝓝 0) (𝓝 0)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC hδ)
    · intro ε
      exact bot_le
    · intro ε
      refine iSup_le fun n => iSup_le fun s => iSup_le fun hs => ?_
      calc
        eLpNorm (f n) 1 (P.restrict s) ≤
            eLpNorm (f n) (ENNReal.ofReal q) (P.restrict s) *
              (P s) ^ (1 - q⁻¹) := by
          have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
            ((hf n).restrict (s := s))
          simpa only [ENNReal.toReal_one, one_div, inv_one, ENNReal.toReal_ofReal hq0,
            Measure.restrict_apply_univ] using h
        _ ≤ C * ε ^ (1 - q⁻¹) :=
          mul_le_mul ((eLpNorm_mono_measure (f n) Measure.restrict_le_self).trans (hbound n))
            (ENNReal.rpow_le_rpow hs hδ.le) bot_le bot_le
  · refine ⟨C.toNNReal, fun n => ?_⟩
    rw [ENNReal.coe_toNNReal hC]
    exact (eLpNorm_le_eLpNorm_of_exponent_le hp).trans (hbound n)

/-- Real nonnegative higher moments supply the uniform Lp bound above. -/
theorem uniformIntegrable_of_higher_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℕ → Ω → ℝ) (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hpos : ∀ n z, 0 ≤ f n z) (q : ℝ) (hq : 1 < q) (C : ℝ)
    (hint : ∀ n, Integrable (fun z => Real.rpow (f n z) q) P)
    (hbound : ∀ n, (∫ z, Real.rpow (f n z) q ∂P) ≤ C) :
    UniformIntegrable f 1 P := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  apply uniformIntegrable_of_higher_eLpNorm_bound P f hf q hq
    (ENNReal.ofReal C ^ q⁻¹)
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hq0) ENNReal.ofReal_ne_top)
  intro n
  have hl : (∫⁻ z, ‖f n z‖ₑ ^ q ∂P) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ z, ENNReal.ofReal (Real.rpow (f n z) q) ∂P := by
        apply lintegral_congr
        intro z
        rw [Real.enorm_of_nonneg (hpos n z)]
        simpa only [Real.rpow_eq_pow] using ENNReal.ofReal_rpow_of_nonneg (hpos n z) hq0
      _ = ENNReal.ofReal (∫ z, Real.rpow (f n z) q ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hint n)
          (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (hpos n z) q)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hbound n)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ne_of_gt (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq)))
    ENNReal.ofReal_ne_top (hf n)]
  simpa only [ENNReal.toReal_ofReal hq0, one_div] using
    ENNReal.rpow_le_rpow hl (inv_nonneg.mpr hq0)

/-- A mean-one sequence with uniformly bounded higher moments cannot
converge almost surely to zero. This is a generic analytic helper only. -/
theorem not_tendsto_zero_of_uniform_higher_moments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Integrable (f n) P)
    (hpos : ∀ n z, 0 ≤ f n z) (hmean : ∀ n, (∫ z, f n z ∂P) = 1)
    (q : ℝ) (hq : 1 < q) (C : ℝ)
    (hint : ∀ n, Integrable (fun z => Real.rpow (f n z) q) P)
    (hbound : ∀ n, (∫ z, Real.rpow (f n z) q ∂P) ≤ C) :
    ¬ (∀ᵐ z ∂P, Tendsto (fun n => f n z) atTop (𝓝 0)) := by
  intro hlim
  have hui := uniformIntegrable_of_higher_moment_bound P f
    (fun n => (hf n).aestronglyMeasurable) hpos q hq C hint hbound
  have hl1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hf n).aestronglyMeasurable)
    (memLp_one_iff_integrable.mpr (integrable_zero Ω ℝ P)) hui.1 hlim
  have hc := tendsto_integral_of_L1' (fun _ : Ω => (0 : ℝ))
    (Filter.Eventually.of_forall hf) hl1
  simp only [hmean, integral_zero] at hc
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hc
  exact one_ne_zero h10

end
end LeanPractice.PathOverlap.Internal
