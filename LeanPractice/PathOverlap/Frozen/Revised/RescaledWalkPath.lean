module

public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt
public import LeanPractice.PathOverlap.Frozen.Revised.PolymerPathProbability
public import LeanPractice.PathOverlap.Frozen.Revised.AnnealedFreeEnergy
public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
public import LeanPractice.PathOverlap.Internal.FinitePartition
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.ContinuousMap.Compact

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace LeanPractice.PathOverlap
@[expose] public section

noncomputable def rescaledWalkPath {d N : ℕ} (hd : 0 < d)
    (a : {r : ℝ // 0 < r}) (s : WalkSteps d N) :
    C(Set.Icc (0 : ℝ) 1, Fin d → ℝ) :=
  ⟨fun t i => ∑ k : Fin (N + 1),
    max 0 (1 - |(N : ℝ) * t.val - (k.val : ℝ)|) *
      (walkPositionAt hd s k.val (Nat.le_of_lt_succ k.isLt) i : ℝ) / a.val,
    by fun_prop⟩

end
end LeanPractice.PathOverlap
