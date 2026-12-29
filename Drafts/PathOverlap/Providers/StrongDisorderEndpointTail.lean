module

public import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.EndpointTail

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem arbitrarily_large_endpoint_tail_of_strong_disorder : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (hd3 : 3 ≤ d) (β : AdmissibleTemperature ν),
  let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  ∀ (ρ : ℝ), 0 < ρ → ∀ U : ℝ,
    ∃ u : ℝ, 1 < u ∧ U ≤ u ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P)
      (_hLaw : ∀ j, IdentDistrib (ω j) id P ν),
      StrongDisorder hd ν β₀ β.property.2 P ω →
      ENNReal.ofReal (Real.rpow u (-1 - ρ)) ≤
        P {z | ∃ (n : ℕ) (x : LatticeSite d),
          u < normalizedPointToPointPartitionFunction hd ν β₀ β.property.2
            (fun j => ω j z) n x}
) := by
  exact LeanPractice.PathOverlap.Internal.arbitrarily_large_endpoint_tail_of_strong_disorder_core

end
end LeanPractice.PathOverlap.Internal
