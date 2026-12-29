module

public import LeanPractice.PathOverlap.PolymerModel
public import Mathlib.Analysis.Calculus.Deriv.Basic

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LeanPractice.PathOverlap

universe u

@[expose] public section

noncomputable def rawFiniteFreeEnergy {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (_hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ × LatticeSite d) → Ω → ℝ)
    (_hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (N : ℕ) (_hN : 0 < N) (t : ℝ) : ℝ :=
  (∫ z, Real.log
    ((∑ s : WalkSteps d N,
      Real.exp (t * (∑ k : Fin N, ω (k.val, walkPosition s k) z))) /
      (2 * (d : ℝ)) ^ N) ∂P) / (N : ℝ)

end

end LeanPractice.PathOverlap
