module
public import LeanPractice.PathOverlap.Frozen.Revised.RescaledWalkPath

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

noncomputable def rescaledPolymerPathLaw {d : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (a : {r : ℝ // 0 < r}) :
    ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d → ℝ) :=
  ⟨∑ s : WalkSteps d N, ENNReal.ofReal (polymerPathProbability hd β ω N s) •
    Measure.dirac (rescaledWalkPath hd a s), by
      constructor
      rw [Measure.finsetSum_apply]
      simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun s _ => (Internal.polymerPathProbability_pos hd β ω s).le),
        Internal.sum_polymerPathProbability, ENNReal.ofReal_one]⟩

end
end LeanPractice.PathOverlap
