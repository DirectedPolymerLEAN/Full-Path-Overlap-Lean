module

public import LeanPractice.PathOverlap.Internal.RevisedModelCompatibility
import LeanPractice.PathOverlap.Frozen.FreeEnergyDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology NNReal
set_option linter.unusedVariables false

namespace LeanPractice.PathOverlap.Internal

public section
universe u

public theorem expected_full_path_overlap_le_neg_normalized_free_energy_deriv : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
  (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν)),
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) (hd : 0 < d)
      (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (hIndep : iIndepFun ω P)
      (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (β : ℝ) (hβ : β ∈ Icc βmin βmax),
    let temp : AdmissibleTemperature ν :=
      ⟨β, lt_of_lt_of_le hmin hβ.1, interior_subset (hI hβ)⟩
    ∀ (N : ℕ+),
    let F : AdmissibleTemperature ν → ℝ :=
      normalizedFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N
    ∃ slope : ℝ,
      Tendsto
        (fun t : AdmissibleTemperature ν =>
          (F t - F temp) / (t.val - β))
        (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[≠] β))
        (𝓝 slope) ∧
      c * (∫ z, expectedIntervalOverlap (N := N.val) hd
        (⟨β, le_of_lt (lt_of_lt_of_le hmin hβ.1)⟩ : ℝ≥0)
        (fun j => ω j z) 1 N.val (Nat.le_refl 1)
        (Nat.succ_le_of_lt N.property) (Nat.le_refl N.val) ∂P) ≤ -slope
) := by
  intro ν hν hmean hsecond hexp βmin βmax hmin hmax hI
  obtain ⟨c, hc, hPilot⟩ := LeanPractice.PathOverlap.overlap_le_neg_free_energy_deriv.{u}
    ν hmean hsecond hexp βmin βmax hmin hmax hI
  refine ⟨c, hc, ?_⟩
  intro d hd Ω mΩ P hP ω hIndep hLaw β hβ temp N F
  let j : ℕ × LatticeSite d → ℕ+ × LatticeSite d :=
    fun a => (⟨a.1 + 1, Nat.succ_pos _⟩, a.2)
  have hj : Function.Injective j := by
    intro a b h
    apply Prod.ext
    · exact Nat.add_right_cancel (congrArg (fun a : ℕ+ × LatticeSite d => a.1.val) h)
    · exact congrArg (fun v : ℕ+ × LatticeSite d => v.2) h
  let ξ := fun a => ω (j a)
  have hξ : iIndepFun ξ P := hIndep.precomp hj
  have hL : ∀ a, IdentDistrib (ξ a) id P ν := fun a => hLaw (j a)
  obtain ⟨slope, hDeriv, hBound⟩ := hPilot d hd Ω P ξ hξ hL β hβ N.val N.property
  have hF (t : AdmissibleTemperature ν) :
      F t = rawFiniteFreeEnergy hd ν P ξ hexp hL N.val N.property t.val - cgf id ν t.val := by
    exact congrArg (fun a => a - cgf id ν t.val)
      (originalFiniteFreeEnergy_eq_pilot hd ν P ω hexp hIndep hLaw N t)
  refine ⟨slope, ?_, ?_⟩
  · have hlim := hDeriv.tendsto_slope.comp
      (Filter.tendsto_comap (f := fun t : AdmissibleTemperature ν => t.val)
        (x := 𝓝[≠] β))
    convert hlim using 1
    funext t
    rw [hF t, hF temp]
    simp only [Function.comp_apply, slope_def_field, temp]
  · have hOverlap := integral_congr_ae (μ := P) (Eventually.of_forall fun z =>
      expected_full_overlap_eq_pilot hd ν temp (fun a => ω a z) N)
    exact (congrArg (fun a : ℝ => c * a) hOverlap).trans_le hBound

end
end LeanPractice.PathOverlap.Internal
