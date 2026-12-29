-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergy
import LeanPractice.PathOverlap.Internal.NormalizedFreeEnergySpec

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

/-- The normalized free energy has the corresponding limits in every iid
realization, with its bounds and uniqueness. -/
theorem normalizedFreeEnergy_spec : (
∀ {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (β : AdmissibleTemperature ν),
    let F := normalizedFreeEnergy hd ν hmean hsecond hexp β
    let FN (N : ℕ+) := normalizedFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β
    let H (N : ℕ+) (z : Ω) := Real.log
      (Real.exp (-(N.val : ℝ) * cgf id ν β.val) * partitionFunction hd
        (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) (fun j => ω j z) N.val) / (N.val : ℝ)
    Tendsto FN atTop (𝓝 F) ∧
      (∀ᵐ z ∂P, Tendsto (fun N => H N z) atTop (𝓝 F)) ∧
      (∀ N : ℕ+, Integrable (fun z => |H N z - F|) P) ∧
      Tendsto (fun N : ℕ+ => ∫ z, |H N z - F| ∂P) atTop (𝓝 (0 : ℝ)) ∧
      (∀ N : ℕ+, -cgf id ν β.val ≤ FN N ∧ FN N ≤ F) ∧
      -cgf id ν β.val ≤ F ∧ F ≤ 0 ∧
      (∀ g : ℝ, Tendsto FN atTop (𝓝 g) → g = F)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.normalizedFreeEnergy_spec_proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
