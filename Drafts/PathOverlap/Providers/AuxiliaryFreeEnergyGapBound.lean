module

public import LeanPractice.PathOverlap.AuxiliaryFreeEnergies
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LeftRightNhds
import LeanPractice.PathOverlap.Internal.AuxiliarySecantGap

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem auxiliary_normalized_free_energy_gap_bound : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0)
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) (τ : ℝ)
    (_hτ : 0 < τ) (_hτβ : τ < β.val),
    ∃ c : ℝ, 0 < c ∧
    ∀ (ε : ℝ) (_hε : 0 < ε), ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (hd : 0 < d),
    let f : ℝ → ℝ := auxiliaryFreeEnergy hd ν hmean hsecond hexp β
    let F : ℝ → ℝ := auxiliaryNormalizedFreeEnergy hd ν hmean hsecond hexp β
    ∀ (t : ℝ), t ∈ Set.Icc (-τ) τ → DifferentiableAt ℝ f t →
      -F t ≤ ε + (C / c) *
        (deriv (auxiliaryAnnealedFreeEnergy ν β) t - deriv f t)
) :=
by
  intro ν _ hmean hsecond hexp β τ hτ hτβ
  obtain ⟨c, hc, hbound⟩ := auxiliary_normalized_free_energy_secant_bound
    ν hmean hsecond hexp β τ hτ hτβ
  refine ⟨c, hc, ?_⟩
  intro ε hε
  obtain ⟨C, hC, hCbound⟩ := hbound ε hε
  refine ⟨C, hC, ?_⟩
  intro d hd f F t ht hdiff
  exact gap_le_deriv_of_secant f t (-F t) ε (C / c)
    (deriv (auxiliaryAnnealedFreeEnergy ν β) t) hdiff
    (fun s hst => hCbound d hd s t ht hst)

end
end LeanPractice.PathOverlap.Internal
