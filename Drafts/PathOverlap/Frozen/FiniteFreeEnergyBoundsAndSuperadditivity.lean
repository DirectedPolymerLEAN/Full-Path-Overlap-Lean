-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.FreeEnergies
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Drafts.PathOverlap.Providers.FiniteFreeEnergyBoundsAndSuperadditivity
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology NNReal
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap

public section

/-- Bounds on the finite-volume free energy and superadditivity of the expected log partition
function. -/
public theorem original_finite_free_energy_bounds_and_superadditivity : (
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
  let fN : ℕ+ → ℝ :=
    fun N => originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β
  (∀ N : ℕ+, 0 ≤ fN N ∧ fN N ≤ cgf id ν β.val) ∧
  (∀ M N : ℕ+,
    (M.val : ℝ) * fN M + (N.val : ℝ) * fN N ≤
      ((M + N).val : ℝ) * fN (M + N))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.original_finite_free_energy_bounds_and_superadditivity
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
