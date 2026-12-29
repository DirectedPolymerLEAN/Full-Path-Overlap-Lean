module

public import LeanPractice.PathOverlap.Internal.PolymerMomentComparison.Assembly

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
universe u
namespace LeanPractice.PathOverlap.Providers
public section

theorem normalized_partition_one_add_moment_le_walk_pinning_moment : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (d : ℕ) (hd : 0 < d) (β : AdmissibleTemperature ν),
  let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  let χ := normalizedDisorderWeightVariance ν β₀ β.property.2
  χ ≠ ∞ →
    ∀ (γ : ℝ) (_hγ : 0 < γ) (_hγ1 : γ < 1)
      (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P)
      (_hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ),
      Integrable (fun z => Real.rpow
        (normalizedPartitionFunction hd ν β₀ β.property.2 (fun j => ω j z) N)
        (1 + γ)) P ∧
      (∫ z, Real.rpow
        (normalizedPartitionFunction hd ν β₀ β.property.2 (fun j => ω j z) N)
        (1 + γ) ∂P) ≤
      (∑ s : WalkSteps d N, Real.rpow
        (walkPinningPartitionFunction hd (Real.log (1 + χ.toReal)) s) γ) /
          (2 * (d : ℝ)) ^ N
) :=
by
  intro ν _ d hd β
  dsimp only
  intro hχ γ hγ hγ1 Ω _ P _ ω hI hLaw N
  exact Internal.PolymerMomentComparison.normalized_moment_bound
    hd ν ⟨β.val, β.property.1.le⟩ β.property.2 hχ P ω hI hLaw N γ hγ hγ1.le

end
end LeanPractice.PathOverlap.Providers
