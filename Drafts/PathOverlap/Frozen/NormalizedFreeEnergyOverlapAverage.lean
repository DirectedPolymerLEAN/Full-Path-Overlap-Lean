-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Topology.Order.LeftRightNhds
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFiniteFreeEnergy
import Drafts.PathOverlap.Providers.NormalizedFreeEnergyOverlapAverage
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology NNReal
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap
public section

/-- Lemma 3.3. Up to an arbitrary tolerance, the negative finite-volume normalized free energy
is bounded by a constant times the average expected full-path overlap over shorter horizons
and the given horizon. -/
public theorem neg_normalized_free_energy_le_expected_overlap_average : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
  (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν))
  (ε : ℝ) (hε : 0 < ε),
  ∃ C : ℝ, 0 < C ∧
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
      -normalizedFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N temp ≤
        ε + (C / (N.val : ℝ)) *
          ∑ n : ↥(Finset.Icc (1 : ℕ) N.val),
            ∫ z, expectedIntervalOverlap (N := n.val) hd
              (⟨β, le_of_lt (lt_of_lt_of_le hmin hβ.1)⟩ : ℝ≥0)
              (fun j => ω j z) 1 n.val (Nat.le_refl 1)
              (Finset.mem_Icc.mp n.property).1 (Nat.le_refl n.val) ∂P
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.neg_normalized_free_energy_le_expected_overlap_average
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
