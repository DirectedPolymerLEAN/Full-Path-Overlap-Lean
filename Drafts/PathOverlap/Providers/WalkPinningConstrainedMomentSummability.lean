module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.ConstrainedPartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionGreenFunction
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.ThreeDimensionalAssembly
public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingSummability
import Drafts.PathOverlap.Frozen.WalkPinningThreeDimensionalChangeMeasureEstimate
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap.Internal
public section

theorem walk_pinning_constrained_fractional_moments_summable_at_collision_threshold : (
∀ (d : ℕ) (hd : 0 < d) (_hd3 : 3 ≤ d),
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
    Summable (fun N : ℕ+ =>
      (∑ s : WalkSteps d (N : ℕ),
        Real.rpow (walkPinningConstrainedPartitionFunction hd
          (Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹)) s) γ) /
        (2 * (d : ℝ)) ^ (N : ℕ))
) :=
by
  intro d hd hd3
  by_cases h : d = 3
  · subst d
    refine ⟨6 / 7, by norm_num, by norm_num, ?_⟩
    have hs := LeanPractice.PathOverlap.Internal.ConstrainedSummability.three_dimensional_constrained_moments_summable_of_change_measure
      (LeanPractice.PathOverlap.walk_pinning_three_dimensional_change_measure_estimate (6 / 7) (by norm_num) (by norm_num))
    simpa only [Nat.cast_ofNat, show 2 * (3 : ℝ) = 6 by norm_num] using hs
  · refine ⟨9 / 10, by norm_num, by norm_num, ?_⟩
    exact LeanPractice.PathOverlap.Internal.ConstrainedSummability.constrained_fractional_moments_summable_four_plus hd (by omega)

end
end LeanPractice.PathOverlap.Internal
