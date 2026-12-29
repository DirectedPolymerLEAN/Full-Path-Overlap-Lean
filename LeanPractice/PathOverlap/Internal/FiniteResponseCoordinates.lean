module

public import LeanPractice.PathOverlap.Internal.LocalFreeEnergy
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFiniteFreeEnergy
public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring

/-! Identification of the actual finite normalized quotient slope with the
ordinary derivative of the finite exponential-sum coordinate minus lambda prime.
This is an internal conditional uniqueness lemma; the response theorem supplies
its limit premise at each use. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section
universe u

theorem normalizedFiniteFreeEnergy_slope_eq {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (N : ℕ+) (β : AdmissibleTemperature ν)
    (hβ : β.val ∈ interior (integrableExpSet id ν)) (s : ℝ)
    (hs : Tendsto (fun t : AdmissibleTemperature ν =>
      (normalizedFiniteFreeEnergy hd ν P X hexp hi hLaw N t -
        normalizedFiniteFreeEnergy hd ν P X hexp hi hLaw N β) / (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[≠] β.val)) (𝓝 s)) :
    s = deriv (canonicalFiniteCoordinate hd ν hexp N) β.val - deriv (cgf id ν) β.val := by
  let g := canonicalFiniteCoordinate hd ν hexp N
  have hg := (canonicalFiniteCoordinate_differentiable hd ν hexp N β.val).hasDerivAt
  have hAnn := (analyticAt_cgf hβ).differentiableAt.hasDerivAt
  have h := (hg.sub hAnn).tendsto_slope.comp
    (Filter.tendsto_comap (f := fun t : AdmissibleTemperature ν => t.val))
  have heq (t : AdmissibleTemperature ν) :
      normalizedFiniteFreeEnergy hd ν P X hexp hi hLaw N t = g t.val - cgf id ν t.val := by
    rw [normalizedFiniteFreeEnergy, ← canonicalFiniteCoordinate_eq hd ν hexp P X hi hLaw N t]
  have ht : Tendsto (fun t : AdmissibleTemperature ν =>
      (normalizedFiniteFreeEnergy hd ν P X hexp hi hLaw N t -
        normalizedFiniteFreeEnergy hd ν P X hexp hi hLaw N β) / (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[≠] β.val))
      (𝓝 (deriv g β.val - deriv (cgf id ν) β.val)) := by
    apply h.congr'
    exact Eventually.of_forall fun t => by
      simp only [Function.comp_def, slope_def_field, Pi.sub_apply, heq, g]
  let := admissible_filter_neBot β hβ (𝓝[≠] β.val) nhdsWithin_le_nhds
  exact tendsto_nhds_unique hs ht

end
end LeanPractice.PathOverlap.Internal
