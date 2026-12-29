-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.IntervalDisorder
import Drafts.PathOverlap.Providers.IntervalFreeEnergy
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap

public theorem interval_partition_log_ratio_tendsto_free_energy_difference : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (β : AdmissibleTemperature ν)
  (hβ : β.val ∈ interior (integrableExpSet id ν))
  (t : ℝ) (hpos : 0 < β.val + t)
  (ht : β.val + t ∈ interior (integrableExpSet id ν))
  (η₀ : ℝ) (hη₀ : η₀ ∈ Ioc (0 : ℝ) 1),
  let βt : AdmissibleTemperature ν :=
    ⟨β.val + t, hpos, interior_subset ht⟩
  let f : AdmissibleTemperature ν → ℝ :=
    originalFreeEnergy hd ν hmean hsecond hexp
  Tendsto
    (fun N : ℕ+ => sSup {q : ℝ |
      ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
        η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧
        q = ∫ z, |Real.log
            (intervalPerturbedPartitionFunction (N := N.val) hd
              (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0)
              (fun j => ω j z) a b ha hab hb t /
            partitionFunction hd (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0)
              (fun j => ω j z) N.val) /
          ((Finset.Icc a b).card : ℝ) - (f βt - f β)| ∂P})
    atTop (𝓝 (0 : ℝ))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.interval_partition_log_ratio_tendsto_free_energy_difference
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
