module

public import LeanPractice.PathOverlap.AuxiliaryFreeEnergies
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LeftRightNhds
import Drafts.PathOverlap.Frozen.AuxiliaryFreeEnergyDerivativeOverlap
import Drafts.PathOverlap.Frozen.AuxiliaryAnnealedFreeEnergySmoothDerivative
import LeanPractice.PathOverlap.Internal.AuxiliaryOverlapContact
import LeanPractice.PathOverlap.Internal.AuxiliaryFiniteVolumeAnalysis
import LeanPractice.PathOverlap.Internal.ExpectedOverlapBounds
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem expected_full_path_overlap_tendsto_zero_of_normalized_free_energy_eq_zero : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0)
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (d : ℕ) (hd : 0 < d)
    (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (_hIndep : iIndepFun ω P)
    (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (β : AdmissibleTemperature ν),
    let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
    let R : ℕ+ → Ω → ℝ := fun N z =>
      expectedIntervalOverlap (N := N.val) hd b (fun j => ω j z)
        1 N.val (Nat.le_refl 1) (Nat.succ_le_of_lt N.property) (Nat.le_refl N.val)
    normalizedFreeEnergy hd ν hmean hsecond hexp β = 0 →
      (∀ N : ℕ+, Integrable (R N) P) ∧
      Tendsto (fun N : ℕ+ => ∫ z, R N z ∂P) atTop (𝓝 (0 : ℝ))
) :=
by
  intro ν _ hmean hsecond hexp d hd Ω _ P _ ω hi hl β b R hzero
  let f := auxiliaryFreeEnergy hd ν hmean hsecond hexp β
  let hν : Integrable id ν := integrable_disorder_id hexp
  let g (N : ℕ+) (t : ℝ) := auxiliaryFiniteFreeEnergy hd ν P ω hν hl N b t
  have hspec := auxiliaryFreeEnergy_spec hd ν hmean hsecond hexp Ω P ω hi hl β
  have hlim (t : ℝ) : Tendsto (fun N => g N t) atTop (𝓝 (f t)) := (hspec.1 t).1
  have hupper (t : ℝ) : f t ≤ auxiliaryAnnealedFreeEnergy ν β t :=
    sub_nonpos.1 (hspec.2.2.2.1 t)
  have hfzero : f 0 = auxiliaryAnnealedFreeEnergy ν β 0 := by
    apply sub_eq_zero.1
    exact hspec.2.2.2.2.1.trans hzero
  have hRbounds (N : ℕ+) := expected_full_overlap_integrable_and_bounds hd ν P ω hl b N
  refine ⟨fun N => (hRbounds N).1, ?_⟩
  have hz (N : ℕ+) : (fun z => auxiliaryOverlap hd b (fun j => ω j z) N 0) = R N := by
    funext z
    exact auxiliaryOverlap_zero hd b (fun j => ω j z) N
  let τ := β.val / 2
  have hτ : 0 < τ := half_pos β.property.1
  have hτβ : τ < β.val := half_lt_self β.property.1
  obtain ⟨c, hc, hresponse⟩ :=
    LeanPractice.PathOverlap.expected_auxiliary_overlap_le_neg_normalized_finite_free_energy_deriv.{u}
      ν hmean hsecond hexp β τ hτ hτβ
  have hJ : (0 : ℝ) ∈ Icc (-τ) τ := ⟨(neg_nonpos.2 hτ.le), hτ.le⟩
  have hresp (N : ℕ+) := hresponse d hd Ω P ω hi hl N 0 hJ
  have hAnn := (LeanPractice.PathOverlap.auxiliary_annealed_free_energy_smooth_derivative ν β).2 0
  have hA : HasDerivAt (auxiliaryAnnealedFreeEnergy ν β)
      (deriv (auxiliaryAnnealedFreeEnergy ν β) 0) 0 := hAnn.1.differentiableAt.hasDerivAt
  have hdiff (N : ℕ+) : DifferentiableAt ℝ (g N) 0 :=
    (differentiable_and_deriv_eq_of_sub (g N) (auxiliaryAnnealedFreeEnergy ν β) 0
      (deriv (auxiliaryAnnealedFreeEnergy ν β) 0) (hresp N).2.1 hA).1
  have hR (N : ℕ+) : c * (∫ z, R N z ∂P) ≤
      deriv (auxiliaryAnnealedFreeEnergy ν β) 0 - deriv (g N) 0 := by
    have heq := (differentiable_and_deriv_eq_of_sub (g N)
      (auxiliaryAnnealedFreeEnergy ν β) 0 (deriv (auxiliaryAnnealedFreeEnergy ν β) 0)
      (hresp N).2.1 hA).2
    have hb := (hresp N).2.2
    rw [hz N] at hb
    change c * (∫ z, R N z ∂P) ≤
      -deriv (fun t => g N t - auxiliaryAnnealedFreeEnergy ν β t) 0 at hb
    linarith only [heq, hb]
  exact overlap_tendsto_zero_of_convex_contact g f (auxiliaryAnnealedFreeEnergy ν β)
    (fun N => ∫ z, R N z ∂P) c hc (fun N => (hRbounds N).2.1)
    (fun N => convexOn_auxiliaryFiniteFreeEnergy hd ν P ω hν hl N b)
    hdiff hlim hupper hfzero hA hR

end
end LeanPractice.PathOverlap.Internal
