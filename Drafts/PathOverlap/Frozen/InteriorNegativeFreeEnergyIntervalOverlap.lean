-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Order.LiminfLimsup
import Drafts.PathOverlap.Providers.InteriorNegativeFreeEnergyIntervalOverlap
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap

/-- Section 4.4. At an interior inverse temperature with negative normalized free energy, the
limiting upper probability of small expected overlap on some macroscopic interval tends to
zero as the threshold decreases to zero. -/
public theorem interior_negative_free_energy_interval_overlap_probability_tendsto_zero : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ t : ℝ, 0 < t ∧
    Integrable (fun x : ℝ => Real.exp (t * |x|)) ν)
  (d : ℕ) (hd : 0 < d)
  (β : AdmissibleTemperature ν)
  (hβ : β.val ∈ interior (integrableExpSet id ν))
  (hF : normalizedFreeEnergy hd ν hmean hsecond hexp β < 0)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P)
  (hLaw : ∀ k, IdentDistrib (ω k) id P ν)
  (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1),
  let β₀ : ℝ≥0 := ⟨β.val, le_of_lt β.property.1⟩
  let q (N : ℕ+) (δ : ℝ) : ℝ :=
    P.real {z | ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
      η * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧
      expectedIntervalOverlap (N := N.val) hd β₀ (fun k => ω k z)
        i j hi hij hj ≤ δ}
  Tendsto
    (fun δ : ℝ => limsup (fun N : ℕ+ => q N δ) atTop)
    (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.interior_negative_free_energy_interval_overlap_probability_tendsto_zero
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
