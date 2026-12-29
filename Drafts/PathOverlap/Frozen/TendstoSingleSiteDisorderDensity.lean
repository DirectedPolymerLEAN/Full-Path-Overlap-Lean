-- FROZEN_ANCHOR_PREFIX_BEGIN
module
import Drafts.PathOverlap.Providers.TendstoSingleSiteDisorderDensity

public import LeanPractice.PathOverlap.Frozen.Revised.AnnealedFreeEnergy

open MeasureTheory Filter Set
open scoped Classical NNReal Topology
namespace LeanPractice.PathOverlap
public section

theorem tendsto_single_site_disorder_density : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0) (_hβ : 0 < β),
  let w := fun a t : ℝ => Real.exp ((β : ℝ) * t) / (1 - a + a * Real.exp ((β : ℝ) * t))
  let D := fun a t => w a t / (∫ r, w a r ∂ν)
  (∀ a ∈ Ioc (0 : ℝ) 1, Integrable (w a) ν ∧ 0 < (∫ t, w a t ∂ν) ∧
    (∫ t, D a t ∂ν) = 1) ∧
  (annealedFreeEnergy ν β < ⊤ →
    let f := fun t : ℝ => Real.exp ((β : ℝ) * t - (annealedFreeEnergy ν β).toReal)
    (∀ t, Tendsto (fun a => D a t) (𝓝[>] 0) (𝓝 (f t))) ∧
    Tendsto (fun a => ∫ t, |D a t - f t| ∂ν) (𝓝[>] 0) (𝓝 0)) ∧
  (annealedFreeEnergy ν β = ⊤ →
    ∀ K : ℝ, Tendsto (fun a => ∫ t in Iic K, D a t ∂ν) (𝓝[>] 0) (𝓝 0))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.tendsto_single_site_disorder_density
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
