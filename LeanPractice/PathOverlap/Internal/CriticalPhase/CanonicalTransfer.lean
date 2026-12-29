module

public import LeanPractice.PathOverlap.Internal.IidFreeEnergy
public import LeanPractice.PathOverlap.Internal.FinitePartitionMaxima
public import Drafts.PathOverlap.Frozen.LibraryNormalizedPointToPlanePartitionFunctionComparison

/-!
# Passing from the canonical environment to a realization of the disorder

The whole field has the joint product law even if its coordinates are only
almost everywhere measurable. The real partition function is positive, so
the certified comparison at time zero and the origin transfers convergence
at every finite nonnegative limit. These arguments adapt the application
checks from the independent review of the critical-temperature statements.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal.CriticalPhase
public section

variable {d : ℕ}

theorem ae_of_canonical_disorder (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun X P) (hl : ∀ j, IdentDistrib (X j) id P ν)
    (p : (ℕ+ × LatticeSite d → ℝ) → Prop)
    (h : ∀ᵐ η ∂(Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)), p η) :
    ∀ᵐ z ∂P, p (fun j => X j z) := by
  have eq := identDistrib_iid_common_law ν P (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν))
    X (fun j η => η j) hi (canonical_disorder_iIndepFun d ν) hl (canonical_disorder_identDistrib d ν)
  apply ae_of_ae_map eq.aemeasurable_fst
  rw [eq.map_eq]
  change ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)).map id, p z
  rwa [Measure.map_id]

theorem tendsto_normalizedPartitionFunction_of_library (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (he : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (η : ℕ+ × LatticeSite d → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (h : Tendsto (fun n : ℕ => DirectedPolymer.normalizedPointToPlanePartitionFunction
      (DirectedPolymer.simpleSymmetricStepDistribution ⟨d, hd⟩) ν β he η
      0 n (Nat.zero_le _) 0) atTop (𝓝 (ENNReal.ofReal L))) :
    Tendsto (normalizedPartitionFunction hd ν β he η) atTop (𝓝 L) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  have heq (n : ℕ) : (DirectedPolymer.normalizedPointToPlanePartitionFunction
      (DirectedPolymer.simpleSymmetricStepDistribution ⟨d, hd⟩) ν β he η
      0 n (Nat.zero_le _) 0).toReal = normalizedPartitionFunction hd ν β he η n := by
    exact (congrArg ENNReal.toReal
      (library_normalizedPointToPlanePartitionFunction_eq_normalizedPartitionFunction
        (d := ⟨d, hd⟩) ν β he η n)).trans
          (ENNReal.toReal_ofReal (normalizedPartitionFunction_pos hd ν β he η n).le)
  simpa only [Function.comp_def, heq, ENNReal.toReal_ofReal hL] using ht

end
end LeanPractice.PathOverlap.Internal.CriticalPhase
