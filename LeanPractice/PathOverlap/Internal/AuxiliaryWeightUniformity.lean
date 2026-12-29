module

public import Drafts.PathOverlap.Frozen.AuxiliaryNormalizedWeightUniformBounds
public import LeanPractice.PathOverlap.Internal.AuxiliaryOneSite
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform integrability and moments of the boundedly perturbed one-site weights. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem continuous_auxiliaryNormalizedWeight
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t : ℝ) :
    Continuous (auxiliaryNormalizedWeight ν β t) := by
  exact Real.continuous_exp.comp
    (((continuous_const.mul continuous_id).add
      (continuous_const.mul continuous_boundedDisorderObservable)).sub continuous_const)

theorem uniformIntegrable_auxiliaryNormalizedWeight_on_Icc
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (τ : ℝ) (hτ : 0 < τ) (hτβ : τ < β.val) :
    UniformIntegrable
      (fun t : Set.Icc (-τ) τ => fun x : ℝ =>
        auxiliaryNormalizedWeight ν β (t : ℝ) x) 1 ν := by
  let G : ℝ → ℝ := fun x => Real.exp (2 * τ) * auxiliaryNormalizedWeight ν β 0 x
  have hG : Integrable G ν := (integrable_auxiliaryNormalizedWeight ν β 0).const_mul _
  have hU : UniformIntegrable (fun _ : Set.Icc (-τ) τ => G) 1 ν :=
    uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.2 hG)
  have hm (t : Set.Icc (-τ) τ) :
      AEStronglyMeasurable (auxiliaryNormalizedWeight ν β (t : ℝ)) ν :=
    (integrable_auxiliaryNormalizedWeight ν β t).aestronglyMeasurable
  have hdom (t : Set.Icc (-τ) τ) :
      (fun x => ‖auxiliaryNormalizedWeight ν β (t : ℝ) x‖ₑ) ≤ᵐ[ν]
        (fun x => ‖G x‖ₑ) := by
    apply Filter.Eventually.of_forall
    intro x
    apply enorm_le_iff_norm_le.2
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (auxiliaryNormalizedWeight_pos ν β t x),
      abs_of_pos (mul_pos (Real.exp_pos _) (auxiliaryNormalizedWeight_pos ν β 0 x))]
    exact (LeanPractice.PathOverlap.auxiliary_normalized_weight_uniform_bounds
      ν β τ hτ hτβ t t.property x).2.1
  refine ⟨hU.1.ae_mono hm hdom, ?_⟩
  obtain ⟨C, hC⟩ := hU.2
  exact ⟨C, fun t => (eLpNorm_mono_enorm_ae (hm t) (hdom t)).trans (hC t)⟩

theorem negative_log_auxiliaryNormalizedWeight_sq_uniform_bound
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsecond : Integrable (fun x : ℝ => x ^ 2) ν)
    (β : AdmissibleTemperature ν) (τ : ℝ) (hτ : 0 < τ) (hτβ : τ < β.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ∈ Set.Icc (-τ) τ →
      Integrable (fun x : ℝ =>
        (max (-Real.log (auxiliaryNormalizedWeight ν β t x)) 0) ^ 2) ν ∧
      (∫ x, (max (-Real.log (auxiliaryNormalizedWeight ν β t x)) 0) ^ 2 ∂ν) ≤ C := by
  let K : ℝ := |auxiliaryAnnealedFreeEnergy ν β 0| + 2 * τ
  let B : ℝ → ℝ := fun x => 2 * β.val ^ 2 * x ^ 2 + 2 * K ^ 2
  have hB : Integrable B ν := (hsecond.const_mul _).add (integrable_const _)
  refine ⟨∫ x, B x ∂ν, integral_nonneg (fun x => by dsimp [B]; positivity), ?_⟩
  intro t ht
  have hm : AEStronglyMeasurable
      (fun x : ℝ => (max (-Real.log (auxiliaryNormalizedWeight ν β t x)) 0) ^ 2) ν := by
    exact ((((continuous_auxiliaryNormalizedWeight ν β t).log
      (fun x => (auxiliaryNormalizedWeight_pos ν β t x).ne')).neg.max
      continuous_const).pow 2).measurable.aestronglyMeasurable
  have hbound (x : ℝ) :
      (max (-Real.log (auxiliaryNormalizedWeight ν β t x)) 0) ^ 2 ≤ B x := by
    have h := (LeanPractice.PathOverlap.auxiliary_normalized_weight_uniform_bounds
      ν β τ hτ hτβ t ht x).2.2
    have hK : 0 ≤ K := add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) hτ.le)
    have h' : max (-Real.log (auxiliaryNormalizedWeight ν β t x)) 0 ≤ β.val * |x| + K := by
      dsimp [K]
      linarith only [h]
    calc
      _ ≤ (β.val * |x| + K) ^ 2 :=
        (sq_le_sq₀ (le_max_right _ _) (add_nonneg
          (mul_nonneg β.property.1.le (abs_nonneg x)) hK)).2 h'
      _ ≤ 2 * (β.val * |x|) ^ 2 + 2 * K ^ 2 := by
        nlinarith only [sq_nonneg (β.val * |x| - K)]
      _ = B x := by dsimp [B]; rw [mul_pow, sq_abs]; ring
  have hi : Integrable
      (fun x : ℝ => (max (-Real.log (auxiliaryNormalizedWeight ν β t x)) 0) ^ 2) ν := by
    apply hB.mono' hm
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbound x
  exact ⟨hi, integral_mono hi hB hbound⟩

theorem integrable_sqrt_auxiliaryNormalizedWeight
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t : ℝ) :
    Integrable (fun x : ℝ => Real.sqrt (auxiliaryNormalizedWeight ν β t x)) ν := by
  have hG : Integrable (fun x : ℝ => 1 + auxiliaryNormalizedWeight ν β t x) ν :=
    (integrable_const 1).add (integrable_auxiliaryNormalizedWeight ν β t)
  apply hG.mono' (Real.continuous_sqrt.comp
    (continuous_auxiliaryNormalizedWeight ν β t)).measurable.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  change ‖Real.sqrt (auxiliaryNormalizedWeight ν β t x)‖ ≤
    1 + auxiliaryNormalizedWeight ν β t x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (Real.sqrt_le_left (add_nonneg zero_le_one
    (auxiliaryNormalizedWeight_pos ν β t x).le)).2
  nlinarith only [(auxiliaryNormalizedWeight_pos ν β t x).le,
    sq_nonneg (auxiliaryNormalizedWeight ν β t x)]

theorem integral_sqrt_auxiliaryNormalizedWeight_pos
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t : ℝ) :
    0 < ∫ x, Real.sqrt (auxiliaryNormalizedWeight ν β t x) ∂ν := by
  rw [integral_pos_iff_support_of_nonneg (fun x => Real.sqrt_nonneg _)
    (integrable_sqrt_auxiliaryNormalizedWeight ν β t)]
  have hs : Function.support (fun x : ℝ => Real.sqrt (auxiliaryNormalizedWeight ν β t x)) = Set.univ := by
    ext x
    simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
    exact (Real.sqrt_pos.2 (auxiliaryNormalizedWeight_pos ν β t x)).ne'
  rw [hs, measure_univ]
  exact zero_lt_one

theorem sqrt_auxiliaryNormalizedWeight_uniform_lower_bound
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (τ : ℝ) (hτ : 0 < τ) (hτβ : τ < β.val)
    (t : ℝ) (ht : t ∈ Set.Icc (-τ) τ) :
    Real.exp (-τ) * (∫ x, Real.sqrt (auxiliaryNormalizedWeight ν β 0 x) ∂ν) ≤
      ∫ x, Real.sqrt (auxiliaryNormalizedWeight ν β t x) ∂ν := by
  rw [← integral_const_mul]
  apply integral_mono ((integrable_sqrt_auxiliaryNormalizedWeight ν β 0).const_mul _)
    (integrable_sqrt_auxiliaryNormalizedWeight ν β t)
  intro x
  have h := Real.sqrt_le_sqrt (LeanPractice.PathOverlap.auxiliary_normalized_weight_uniform_bounds
    ν β τ hτ hτβ t ht x).1
  rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half] at h
  have he : (-2 * τ) / 2 = -τ := by ring
  rwa [he] at h

end
end LeanPractice.PathOverlap.Internal
