-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.AuxiliaryFreeEnergies
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LeftRightNhds
import Drafts.PathOverlap.Providers.VanishingOverlapFinite

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap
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
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.expected_full_path_overlap_tendsto_zero_of_normalized_free_energy_eq_zero
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
