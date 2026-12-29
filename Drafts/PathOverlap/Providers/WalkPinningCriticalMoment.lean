module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.PartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionGreenFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import LeanPractice.PathOverlap.WalkPinningMomentSummability
import Drafts.PathOverlap.Frozen.WalkPinningConstrainedMomentSummability
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap.Internal
public section

theorem uniform_walk_pinning_fractional_moment_at_collision_threshold : (
∀ (d : ℕ) (hd : 0 < d) (_hd3 : 3 ≤ d),
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ,
      (∑ s : WalkSteps d N, Real.rpow
        (walkPinningPartitionFunction hd
          (Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹)) s) γ) /
        (2 * (d : ℝ)) ^ N ≤ C
) :=
by
  intro d hd hd3
  obtain ⟨γ, hγ, hγ1, hs⟩ := LeanPractice.PathOverlap.walk_pinning_constrained_fractional_moments_summable_at_collision_threshold d hd hd3
  have hh : 0 ≤ Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹) :=
    Real.log_nonneg (le_add_of_nonneg_right (inv_nonneg.mpr ENNReal.toReal_nonneg))
  obtain ⟨C, hC, hbound⟩ := LeanPractice.PathOverlap.Internal.uniform_free_moments_of_summable_constrained
    hd hh hγ hγ1.le hs
  exact ⟨γ, hγ, hγ1, C, hC, hbound⟩

end
end LeanPractice.PathOverlap.Internal
