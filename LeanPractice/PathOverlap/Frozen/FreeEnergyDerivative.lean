-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.RawFiniteFreeEnergy
import LeanPractice.PathOverlap.Internal.FreeEnergyDerivative

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LeanPractice.PathOverlap

universe u

set_option linter.unusedVariables false in
/-- Lemma 3.1 of Path_Overlap_v3, the derivative bound on expected overlap. -/
public theorem overlap_le_neg_free_energy_deriv :
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0)
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
    (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν)),
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ) (hd : 0 < d)
        (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : (ℕ × LatticeSite d) → Ω → ℝ)
        (hIndep : iIndepFun ω P)
        (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
        (β : ℝ) (hβ : β ∈ Icc βmin βmax),
      let temp : AdmissibleTemperature ν :=
        ⟨β, lt_of_lt_of_le hmin hβ.1, interior_subset (hI hβ)⟩
      ∀ (N : ℕ) (hN : 0 < N),
        ∃ slope : ℝ,
          HasDerivAt
            (fun t => rawFiniteFreeEnergy hd ν P ω hexp hLaw N hN t - cgf id ν t)
            slope β ∧
          c * (∫ z, fullPathOverlap hd ν temp (fun j => ω j z) N hN ∂P) ≤ -slope :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.overlap_le_neg_free_energy_deriv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
