module

public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
public import LeanPractice.PathOverlap.PartitionMaxima
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.EndpointTailAnalytic
import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.EndpointTailLaw
import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.StrictCollisionCondition
import LeanPractice.PathOverlap.Internal.PolymerSuprema

/-!
The endpoint tail bound (A.5). Strong disorder gives the strict collision
condition and hence an infinite expectation for the supremum over endpoints
and times. The canonical i.i.d. field fixes a single tail law that applies
to every realization of the model with the same disorder law.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem arbitrarily_large_endpoint_tail_of_strong_disorder_core : (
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
  classical
  intro ν _ hmean hsecond hexp d hd hd3 β
  let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  dsimp only
  intro ρ hρ U
  let J := ℕ+ × LatticeSite d
  let Q : Measure (J → ℝ) := Measure.infinitePi (fun _ : J => ν)
  let ξ : J → (J → ℝ) → ℝ := fun j η => η j
  have : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  have hiQ : iIndepFun ξ Q := canonical_disorder_iIndepFun d ν
  have hlQ : ∀ j, IdentDistrib (ξ j) id Q ν := canonical_disorder_identDistrib d ν
  let F : (J → ℝ) → ℝ≥0∞ := fun η =>
    ⨆ n : ℕ, ⨆ x : LatticeSite d,
      ENNReal.ofReal (normalizedPointToPointPartitionFunction hd ν β₀ β.property.2 η n x)
  have hFm : Measurable F := measurable_normalized_endpoint_supremum hd ν β₀ β.property.2
  by_cases hTop : (∫⁻ η, F η ∂Q) = ⊤
  · obtain ⟨u, hu, hU, hTail⟩ :=
      exists_large_power_tail_of_lintegral_eq_top Q F hFm.aemeasurable hTop ρ hρ U
    refine ⟨u, hu, hU, ?_⟩
    intro Ω _ P _ ω hIndep hLaw _hStrong
    have hu₀ : 0 ≤ u := (zero_lt_one.trans hu).le
    have hCanonical : ENNReal.ofReal (Real.rpow u (-1 - ρ)) ≤
        Q {η | ∃ (n : ℕ) (x : LatticeSite d),
          u < normalizedPointToPointPartitionFunction hd ν β₀ β.property.2
            (fun j => ξ j η) n x} := by
      simpa only [F, lt_iSup_iff,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu₀] using hTail
    rw [measure_endpoint_exceedance_eq_of_iid_law hd ν β₀ β.property.2
      Q P ξ ω hiQ hIndep hlQ hLaw u hu₀] at hCanonical
    exact hCanonical
  · refine ⟨max (2 : ℝ) U, ?_, le_max_right _ _, ?_⟩
    · exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
    intro Ω _ P _ ω hIndep hLaw hStrong
    have hχG := one_lt_variance_mul_green_of_strong_disorder
      ν hmean hsecond hexp d hd hd3 β Ω P ω hIndep hLaw hStrong
    have hActualTop := lintegral_endpoint_supremum_eq_top_of_strong_disorder
      hd ν β₀ β.property.2 hd3 hχG P ω hIndep hLaw hStrong
    have hEqual := (identDistrib_normalized_endpoint_supremum hd ν β₀ β.property.2
      Q P ξ ω hiQ hIndep hlQ hLaw).lintegral_eq
    exact False.elim (hTop (hEqual.trans hActualTop))

end
end LeanPractice.PathOverlap.Internal
