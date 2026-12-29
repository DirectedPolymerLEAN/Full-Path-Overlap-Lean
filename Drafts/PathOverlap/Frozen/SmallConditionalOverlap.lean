-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Probability.Independence.Basic
import Drafts.PathOverlap.Providers.SmallConditionalOverlap
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap

public section

/-- Proposition 2.1. With infinite annealed free energy, the probability of small conditional
overlap on some macroscopic interval tends to zero with the threshold, uniformly in the
horizon. -/
public theorem small_conditional_overlap_probability_tendsto_zero : (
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
  let A (N : ℕ+) (δ : ℝ) (z : Ω) (s : WalkSteps d N.val) : Prop :=
    ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η * (N.val : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) ∧
      conditionalOverlap hd β (fun j => ω j z) a b ha hab hb s ≤ δ
  let p (N : ℕ+) (δ : ℝ) : ℝ :=
    ∫ z, (∑ s : WalkSteps d N.val,
      if A N δ z s then polymerPathProbability hd β (fun j => ω j z) N.val s
      else 0) ∂P
  Tendsto
    (fun δ : ℝ => sSup (Set.range (fun N : ℕ+ => p N δ)))
    (𝓝[>] (0 : ℝ)) (𝓝 0)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.small_conditional_overlap_probability_tendsto_zero
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
