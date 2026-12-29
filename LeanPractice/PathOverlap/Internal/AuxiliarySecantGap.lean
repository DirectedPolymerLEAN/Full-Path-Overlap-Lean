module

public import LeanPractice.PathOverlap.AuxiliaryFreeEnergies
public import LeanPractice.PathOverlap.Internal.ConvexSecantLimits
public import Drafts.PathOverlap.Frozen.AuxiliaryFreeEnergyDerivativeOverlap
public import Drafts.PathOverlap.Frozen.AuxiliaryFreeEnergyIncrementOverlap
public import Drafts.PathOverlap.Frozen.AuxiliaryAnnealedFreeEnergySmoothDerivative
import LeanPractice.PathOverlap.Internal.AuxiliaryFiniteVolumeAnalysis
import Mathlib.Tactic.Linarith

/-! The actual finite auxiliary response and deletion estimates imply a secant
bound for the actual limiting free energy, with constants chosen before dimension. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem auxiliary_normalized_free_energy_secant_bound
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) (τ : ℝ) (hτ : 0 < τ) (hτβ : τ < β.val) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (hd : 0 < d),
      let f : ℝ → ℝ := auxiliaryFreeEnergy hd ν hmean hsecond hexp β
      let F : ℝ → ℝ := auxiliaryNormalizedFreeEnergy hd ν hmean hsecond hexp β
      ∀ s t : ℝ, t ∈ Icc (-τ) τ → s < t →
        -F t ≤ ε + (C / c) *
          (deriv (auxiliaryAnnealedFreeEnergy ν β) t - (f t - f s) / (t - s)) := by
  obtain ⟨c, hc, hresponse⟩ :=
    LeanPractice.PathOverlap.expected_auxiliary_overlap_le_neg_normalized_finite_free_energy_deriv.{0}
      ν hmean hsecond hexp β τ hτ hτβ
  refine ⟨c, hc, ?_⟩
  intro ε hε
  obtain ⟨C, hC, hincrement⟩ :=
    LeanPractice.PathOverlap.auxiliary_normalized_free_energy_increment_le_expected_overlap.{0}
      ν hmean hsecond hexp β τ hτ hτβ ε hε
  refine ⟨C, hC, ?_⟩
  intro d hd f F s t ht hst
  let Ω := (ℕ+ × LatticeSite d) → ℝ
  let Q : Measure Ω := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let X (j : ℕ+ × LatticeSite d) (z : Ω) := z j
  have hi : iIndepFun X Q := canonical_disorder_iIndepFun d ν
  have hl : ∀ j, IdentDistrib (X j) id Q ν := canonical_disorder_identDistrib d ν
  let hν : Integrable id ν := integrable_disorder_id hexp
  let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  let g (N : ℕ+) (r : ℝ) := auxiliaryFiniteFreeEnergy hd ν Q X hν hl N b r
  let R (N : ℕ+) := ∫ z, auxiliaryOverlap hd b (fun j => X j z) N t ∂Q
  let G (n : ℕ) := if hn : 0 < n then
    auxiliaryNormalizedFiniteFreeEnergy hd ν Q X hν hl ⟨n, hn⟩ β t else 0
  have hs := auxiliaryFreeEnergy_spec hd ν hmean hsecond hexp Ω Q X hi hl β
  have hlim (r : ℝ) : Tendsto (fun N => g N r) atTop (𝓝 (f r)) := (hs.1 r).1
  have hAnn := (LeanPractice.PathOverlap.auxiliary_annealed_free_energy_smooth_derivative ν β).2 t
  have hA : HasDerivAt (auxiliaryAnnealedFreeEnergy ν β)
      (deriv (auxiliaryAnnealedFreeEnergy ν β) t) t := hAnn.1.differentiableAt.hasDerivAt
  have hresp (N : ℕ+) := hresponse d hd Ω Q X hi hl N t ht
  have hdiff (N : ℕ+) : DifferentiableAt ℝ (g N) t :=
    (differentiable_and_deriv_eq_of_sub (g N) (auxiliaryAnnealedFreeEnergy ν β) t
      (deriv (auxiliaryAnnealedFreeEnergy ν β) t) (hresp N).2.1 hA).1
  have hR (N : ℕ+) : c * R N ≤ deriv (auxiliaryAnnealedFreeEnergy ν β) t - deriv (g N) t := by
    have heq := (differentiable_and_deriv_eq_of_sub (g N)
      (auxiliaryAnnealedFreeEnergy ν β) t (deriv (auxiliaryAnnealedFreeEnergy ν β) t)
      (hresp N).2.1 hA).2
    have hb := (hresp N).2.2
    change c * R N ≤ -deriv (fun r => g N r - auxiliaryAnnealedFreeEnergy ν β r) t at hb
    linarith only [hb, heq]
  have hstep (N : ℕ+) : ((N.val : ℝ) - 1) * G (N.val - 1) - (N.val : ℝ) * G N.val ≤
      ε + C * R N := (hincrement d hd Ω Q X hi hl N t ht).2
  have hmean (N : ℕ+) : -(g N t - auxiliaryAnnealedFreeEnergy ν β t) ≤
      ε + C * positiveCesaroMean R N := by
    have hm := neg_le_positiveCesaroMean_of_increment G R ε C hstep N
    have hG : G N.val = g N t - auxiliaryAnnealedFreeEnergy ν β t := by
      dsimp only [G]
      split_ifs with hn
      · rfl
      · exact (hn N.property).elim
    rw [hG] at hm
    exact hm
  exact limit_gap_le_secant_of_response g f R (auxiliaryAnnealedFreeEnergy ν β t)
    (deriv (auxiliaryAnnealedFreeEnergy ν β) t) ε C c s t hc hC.le hst
    (fun N => convexOn_auxiliaryFiniteFreeEnergy hd ν Q X hν hl N b)
    hdiff hlim hR hmean

end
end LeanPractice.PathOverlap.Internal
