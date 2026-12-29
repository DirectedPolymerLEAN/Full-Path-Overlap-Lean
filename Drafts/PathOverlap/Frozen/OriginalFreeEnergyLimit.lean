-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.FreeEnergies
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Drafts.PathOverlap.Providers.OriginalFreeEnergyLimit
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology NNReal
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap

public section

/-- The log partition function divided by the horizon converges almost surely and in mean to the
same deterministic limit as the finite-volume free energy. -/
public theorem exists_unique_original_free_energy_limit : (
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
  (β : AdmissibleTemperature ν),
  let H : ℕ+ → Ω → ℝ := fun N z =>
    Real.log (partitionFunction hd
      (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0)
      (fun j => ω j z) N.val) / (N.val : ℝ)
  ∃! f : ℝ,
    Tendsto
      (fun N : ℕ+ => originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β)
      atTop (𝓝 f) ∧
    (∀ᵐ z ∂P, Tendsto (fun N : ℕ+ => H N z) atTop (𝓝 f)) ∧
    (∀ N : ℕ+, Integrable (fun z => |H N z - f|) P) ∧
    Tendsto (fun N : ℕ+ => ∫ z, |H N z - f| ∂P) atTop (𝓝 (0 : ℝ)) ∧
    (∀ N : ℕ+, originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β ≤ f) ∧
    0 ≤ f ∧ f ≤ cgf id ν β.val
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.exists_unique_original_free_energy_limit
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
