-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.Revised.OriginalFreeEnergy
import LeanPractice.PathOverlap.Internal.OriginalFreeEnergySpec

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

/-- The original free energy is the common deterministic, almost-sure and L1
limit in every iid realization, with its bounds and uniqueness. -/
theorem originalFreeEnergy_spec : (
∀ {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (β : AdmissibleTemperature ν),
    let f := originalFreeEnergy hd ν hmean hsecond hexp β
    let fN (N : ℕ+) := originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β
    let H (N : ℕ+) (z : Ω) := Real.log (partitionFunction hd
      (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) (fun j => ω j z) N.val) / (N.val : ℝ)
    Tendsto fN atTop (𝓝 f) ∧
      (∀ᵐ z ∂P, Tendsto (fun N => H N z) atTop (𝓝 f)) ∧
      (∀ N : ℕ+, Integrable (fun z => |H N z - f|) P) ∧
      Tendsto (fun N : ℕ+ => ∫ z, |H N z - f| ∂P) atTop (𝓝 (0 : ℝ)) ∧
      (∀ N : ℕ+, 0 ≤ fN N ∧ fN N ≤ f) ∧ 0 ≤ f ∧ f ≤ cgf id ν β.val ∧
      (∀ g : ℝ, Tendsto fN atTop (𝓝 g) → g = f)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.originalFreeEnergy_spec_proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
