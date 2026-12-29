-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.PolymerModel
import LeanPractice.PathOverlap.Internal.FreeEnergyOverlapAverage

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical

namespace LeanPractice.PathOverlap

universe u

set_option linter.unusedVariables false in
/-- Lemma 3.2 of Path_Overlap_v3, the finite-volume free-energy bound. -/
public theorem free_energy_le_overlap_average :
    ∀ (d : ℕ) (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0)
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
    (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν))
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (ε : ℝ) (hε : 0 < ε),
    ∃ B : ℝ, 0 < B ∧
      ∀ (β : ℝ) (hβ : β ∈ Icc βmin βmax),
      let temp : AdmissibleTemperature ν :=
        ⟨β, lt_of_lt_of_le hmin hβ.1, interior_subset (hI hβ)⟩
      ∀ (N : ℕ), 0 < N →
        -finiteFreeEnergy hd ν P ω hexp hLaw N temp ≤ ε +
          (B / (N : ℝ)) *
            ∑ i : Fin N, ∫ z,
              fullPathOverlap hd ν temp (fun j => ω j z) (i.val + 1)
                (Nat.zero_lt_succ i.val) ∂P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.free_energy_le_overlap_average
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
