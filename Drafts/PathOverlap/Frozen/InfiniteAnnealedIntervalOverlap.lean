-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.LiminfLimsup
import Drafts.PathOverlap.Providers.InfiniteAnnealedIntervalOverlap
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap

public section

/-- Theorem 1.2(1)(a). With infinite annealed free energy, the limiting upper probability of
small expected overlap on some macroscopic interval tends to zero as the threshold decreases
to zero. -/
public theorem infinite_annealed_interval_overlap_probability_tendsto_zero : (
∀ (d : ℕ) (hd : 0 < d)
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν),
  ∀ (β : ℝ≥0) (hβ : 0 < β)
    (hInfinite : annealedFreeEnergy ν β = ⊤)
    (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1),
  let q (N : ℕ+) (δ : ℝ) : ℝ :=
    P.real {z | ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η * (N.val : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) ∧
      expectedIntervalOverlap (N := N.val) hd β (fun j => ω j z)
        a b ha hab hb ≤ δ}
  Tendsto
    (fun δ : ℝ => Filter.limsup (fun N : ℕ+ => q N δ) atTop)
    (𝓝[>] (0 : ℝ)) (𝓝 0)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.infinite_annealed_interval_overlap_probability_tendsto_zero
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
