module

public import LeanPractice.PathOverlap.AuxiliaryFiniteVolumeDefinitions
public import LeanPractice.PathOverlap.Internal.FinitePartition
public import Mathlib.Analysis.Calculus.Deriv.Basic

import LeanPractice.PathOverlap.Internal.AuxiliaryExpectedResponse
import Mathlib.Analysis.Calculus.Deriv.Add
import Drafts.PathOverlap.Frozen.AuxiliaryAnnealedFreeEnergySmoothDerivative

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem expected_auxiliary_overlap_le_neg_normalized_finite_free_energy_deriv : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (_hmean : (∫ x, x ∂ν) = 0)
    (_hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) (τ : ℝ)
    (_hτ : 0 < τ) (_hτβ : τ < β.val),
    ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) (hd : 0 < d)
      (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P)
      (hLaw : ∀ j, IdentDistrib (ω j) id P ν),
    let hν : Integrable id ν := Internal.integrable_disorder_id hexp
    let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
    ∀ (N : ℕ+) (t : ℝ), t ∈ Set.Icc (-τ) τ →
      Integrable (fun z => auxiliaryOverlap hd b (fun j => ω j z) N t) P ∧
      DifferentiableAt ℝ
        (auxiliaryNormalizedFiniteFreeEnergy hd ν P ω hν hLaw N β) t ∧
      c * (∫ z, auxiliaryOverlap hd b (fun j => ω j z) N t ∂P) ≤
        -deriv (auxiliaryNormalizedFiniteFreeEnergy hd ν P ω hν hLaw N β) t
) :=
by
  intro ν _ hmean hsecond hexp β τ hτ hτβ
  obtain ⟨c, hc, hScalar⟩ := uniform_auxiliary_site_response ν hmean hsecond β τ hτ hτβ
  refine ⟨c, hc, ?_⟩
  intro d hd Ω _ P _ ω hi hl hν b N t ht
  refine ⟨(auxiliary_overlap_integrable_and_bounds hd ν P ω hl b N t).1, ?_⟩
  let X (j : ℕ+ × LatticeSite d) := (hl j).aemeasurable_fst.mk (ω j)
  have hm (j : ℕ+ × LatticeSite d) : Measurable (X j) := (hl j).aemeasurable_fst.measurable_mk
  have hae (j : ℕ+ × LatticeSite d) : ω j =ᵐ[P] X j := (hl j).aemeasurable_fst.ae_eq_mk
  have hX : ∀ᵐ z ∂P, (fun j => ω j z) = (fun j => X j z) :=
    (ae_all_iff.2 hae).mono fun _ hz => funext hz
  have hXi : iIndepFun X P := iIndepFun.congr hae hi
  have hXL (j : ℕ+ × LatticeSite d) : IdentDistrib (X j) id P ν :=
    (IdentDistrib.of_ae_eq (hl j).aemeasurable_fst (hae j)).symm.trans (hl j)
  let jshift (j : ℕ × LatticeSite d) : ℕ+ × LatticeSite d :=
    ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2)
  have hshift : Function.Injective jshift := by
    intro i j hij
    apply Prod.ext
    · have heq := congrArg (fun q : ℕ+ × LatticeSite d => q.1.val) hij
      exact Nat.add_right_cancel heq
    · exact congrArg (fun q : ℕ+ × LatticeSite d => q.2) hij
  let X₀ (j : ℕ × LatticeSite d) (z : Ω) := X (jshift j) z
  have hm₀ (j : ℕ × LatticeSite d) : Measurable (X₀ j) := hm _
  have hi₀ : iIndepFun X₀ P := hXi.precomp hshift
  have hl₀ (j : ℕ × LatticeSite d) : IdentDistrib (X₀ j) id P ν := hXL _
  let D := (∫ z, auxiliaryPathSlope β.val t (fun j => X₀ j z) N.val ∂P) / (N.val : ℝ)
  let m := ∫ x, boundedDisorderObservable x * auxiliaryNormalizedWeight ν β t x ∂ν
  have hFE (r : ℝ) : auxiliaryFiniteFreeEnergy hd ν P ω hν hl N b r =
      auxiliaryFiniteFreeEnergy hd ν P X hν hXL N b r := by
    change (∫ z, Real.log (auxiliaryPartitionFunction hd b (fun j => ω j z) N.val r) ∂P) /
      (N.val : ℝ) =
        (∫ z, Real.log (auxiliaryPartitionFunction hd b (fun j => X j z) N.val r) ∂P) / (N.val : ℝ)
    apply congrArg (fun a : ℝ => a / (N.val : ℝ))
    exact integral_congr_ae (hX.mono fun _ hz =>
      congrArg (fun η => Real.log (auxiliaryPartitionFunction hd b η N.val r)) hz)
  have hDeriv : HasDerivAt (auxiliaryNormalizedFiniteFreeEnergy hd ν P ω hν hl N β) (D - m) t := by
    change HasDerivAt (fun r => auxiliaryFiniteFreeEnergy hd ν P ω hν hl N b r -
      auxiliaryAnnealedFreeEnergy ν β r) (D - m) t
    simp_rw [hFE]
    exact (hasDerivAt_auxiliaryFiniteFreeEnergy_of_measurable hd ν P X hm hν hXL N b t).sub
      ((LeanPractice.PathOverlap.auxiliary_annealed_free_energy_smooth_derivative ν β).2 t).1
  refine ⟨hDeriv.differentiableAt, ?_⟩
  rw [hDeriv.deriv, neg_sub]
  let φ : ℝ → ℝ := fun x => β.val * x + t * boundedDisorderObservable x
  let μ := ν.map φ
  let γ : AdmissibleTemperature μ :=
    ⟨1, zero_lt_one, auxiliary_image_law_one_mem_integrableExpSet ν β t⟩
  have hOverlap : (∫ z, auxiliaryOverlap hd b (fun j => ω j z) N t ∂P) =
      ∫ z, fullPathOverlap hd μ γ (fun j => φ (X₀ j z)) N.val N.property ∂P := by
    calc
      _ = ∫ z, auxiliaryOverlap hd b (fun j => X j z) N t ∂P :=
        integral_congr_ae (hX.mono fun _ hz => congrArg (fun η => auxiliaryOverlap hd b η N t) hz)
      _ = _ := integral_congr_ae (Eventually.of_forall fun z =>
        auxiliary_overlap_eq_image_pilot hd ν β t (fun j => X j z) N)
  rw [hOverlap]
  exact expected_auxiliary_overlap_response hd N.property ν β t hm₀ hi₀ hl₀ c m (hScalar t ht)

end
end LeanPractice.PathOverlap.Internal
