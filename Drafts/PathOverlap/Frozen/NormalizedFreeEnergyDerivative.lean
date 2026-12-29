-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Topology.Order.LeftRightNhds
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFiniteFreeEnergy
import Drafts.PathOverlap.Providers.NormalizedFreeEnergyDerivative
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology NNReal
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap
public section

/-- Lemma 3.2. The negative derivative of the finite-volume normalized free energy bounds a
positive multiple of the expected full-path overlap. -/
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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.expected_full_path_overlap_le_neg_normalized_free_energy_deriv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
