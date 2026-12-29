-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.FreeEnergies
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Drafts.PathOverlap.Providers.LogPartitionFunctionIntegrability
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology NNReal
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap

public section

/-- The log partition function is integrable at each finite horizon and admissible inverse
temperature. -/
public theorem log_partition_function_integrable : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (N : ℕ+) (β : AdmissibleTemperature ν),
  Integrable (fun z => Real.log (partitionFunction hd
    (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0)
    (fun j => ω j z) N.val)) P
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.log_partition_function_integrable
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
