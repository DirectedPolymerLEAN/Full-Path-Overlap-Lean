module

public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
public import LeanPractice.PathOverlap.NormalizedDisorder
public import LeanPractice.PathOverlap.WalkCollisionDefinitions
import Drafts.PathOverlap.Frozen.CollisionMomentBound
import LeanPractice.PathOverlap.Internal.FinitePartitionMaxima
import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.HigherMomentUniformIntegrability

/-!
The strict collision condition (A.4) in the proof of Proposition 1.1.
The proof uses the uniform higher-moment estimate in `CollisionMomentBound`,
including the case of equality. It is independent of the converse implication
from strong disorder to negative normalized free energy.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

/-- Under the original law assumptions in dimension at least three, strong
 disorder implies the strict variance/Green-function condition. The proof uses
 the certified non-strict-threshold higher-moment bound and exact first moments;
 it does not assume any higher moment of the partition functions. -/
theorem one_lt_variance_mul_green_of_strong_disorder
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (d : ℕ) (hd : 0 < d) (hd3 : 3 ≤ d) (β : AdmissibleTemperature ν)
    (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) :
    let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
    StrongDisorder hd ν β₀ β.property.2 P ω →
      1 < normalizedDisorderWeightVariance ν β₀ β.property.2 *
        walkCollisionGreenFunction hd := by
  let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  change StrongDisorder hd ν β₀ β.property.2 P ω →
    1 < normalizedDisorderWeightVariance ν β₀ β.property.2 *
      walkCollisionGreenFunction hd
  intro hStrong
  by_contra hNot
  have hThreshold : normalizedDisorderWeightVariance ν β₀ β.property.2 *
      walkCollisionGreenFunction hd ≤ 1 := le_of_not_gt hNot
  obtain ⟨γ, hγ, _, C, _, hMoment⟩ :=
    uniform_normalized_partition_moment_of_variance_mul_green_le_one
      ν hmean hsecond hexp d hd hd3 β hThreshold
  have hNotZero := not_tendsto_zero_of_uniform_higher_moments P
    (fun N z => normalizedPartitionFunction hd ν β₀ β.property.2 (fun j => ω j z) N)
    (fun N => integrable_normalizedPartitionFunction hd ν β₀ β.property.2
      P ω hIndep hLaw N)
    (fun N z => (normalizedPartitionFunction_pos hd ν β₀ β.property.2
      (fun j => ω j z) N).le)
    (fun N => integral_normalizedPartitionFunction hd ν β₀ β.property.2
      P ω hIndep hLaw N)
    (1 + γ) (lt_add_of_pos_right 1 hγ) C
    (fun N => (hMoment Ω P ω hIndep hLaw N).1)
    (fun N => (hMoment Ω P ω hIndep hLaw N).2)
  exact hNotZero hStrong

end
end LeanPractice.PathOverlap.Internal
