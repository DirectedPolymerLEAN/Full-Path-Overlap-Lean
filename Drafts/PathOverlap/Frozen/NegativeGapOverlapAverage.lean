-- FROZEN_ANCHOR_PREFIX_BEGIN
module
import Drafts.PathOverlap.Providers.NegativeGapOverlapAverage

public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFiniteFreeEnergy
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergy
public import Mathlib.Topology.Order.LeftRightNhds

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

theorem neg_normalized_free_energy_le_overlap_average_of_neg : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (β : AdmissibleTemperature ν)
  (_hβ : β.val ∈ interior (integrableExpSet id ν))
  (_hneg : normalizedFreeEnergy hd ν hmean hsecond hexp β < 0),
  ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (hIndep : iIndepFun ω P)
      (hLaw : ∀ j, IdentDistrib (ω j) id P ν),
    ∀ (N : ℕ+),
      -normalizedFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β ≤
        (C / (N.val : ℝ)) *
          ∑ n : ↥(Finset.Icc (1 : ℕ) N.val),
            ∫ z, expectedIntervalOverlap (N := n.val) hd
              (⟨β.val, β.property.1.le⟩ : ℝ≥0)
              (fun j => ω j z) 1 n.val (Nat.le_refl 1)
              (Finset.mem_Icc.mp n.property).1 (Nat.le_refl n.val) ∂P
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.neg_normalized_free_energy_le_overlap_average_of_neg
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
