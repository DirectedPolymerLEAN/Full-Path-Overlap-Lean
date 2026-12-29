-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.AuxiliaryFiniteVolumeDefinitions
public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import LeanPractice.PathOverlap.Internal.FinitePartition
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Drafts.PathOverlap.Providers.AuxiliaryFreeEnergyLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap
public section

public theorem exists_unique_auxiliary_free_energy_limit : (
∀ {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (_hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (β : AdmissibleTemperature ν),
    let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
    let hν : Integrable id ν := Internal.integrable_disorder_id hexp
    let H (N : ℕ+) (t : ℝ) (z : Ω) : ℝ :=
      Real.log (auxiliaryPartitionFunction hd b (fun j => ω j z) N.val t) /
        (N.val : ℝ)
    let fN (N : ℕ+) (t : ℝ) : ℝ :=
      auxiliaryFiniteFreeEnergy hd ν P ω hν hLaw N b t
    ∃! f : ℝ → ℝ,
      (∀ t : ℝ,
        Tendsto (fun N : ℕ+ => fN N t) atTop (𝓝 (f t)) ∧
        (∀ᵐ z ∂P, Tendsto (fun N : ℕ+ => H N t z) atTop (𝓝 (f t))) ∧
        (∀ N : ℕ+, Integrable (fun z => |H N t z - f t|) P) ∧
        Tendsto (fun N : ℕ+ => ∫ z, |H N t z - f t| ∂P) atTop (𝓝 (0 : ℝ))) ∧
      ConvexOn ℝ Set.univ f ∧
      LipschitzWith 1 f ∧
      (∀ t : ℝ, f t - auxiliaryAnnealedFreeEnergy ν β t ≤ 0) ∧
      f 0 - auxiliaryAnnealedFreeEnergy ν β 0 =
        normalizedFreeEnergy hd ν hmean hsecond hexp β
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.exists_unique_auxiliary_free_energy_limit
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
