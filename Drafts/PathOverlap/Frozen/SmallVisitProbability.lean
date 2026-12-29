-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Probability.Independence.Basic
import Drafts.PathOverlap.Providers.SmallVisitProbability
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap

public section

/-- Lemma 2.2. A joint bound on visiting a site with disorder at most K and with polymer visit
probability at most u, uniform in the time and horizon. -/
public theorem small_visit_probability_disorder_bound : (
∀ (d : ℕ) (hd : 0 < d)
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν),
  ∀ (β : ℝ≥0) (hβ : 0 < β)
    (hInfinite : annealedFreeEnergy ν β = ⊤) (K : ℝ),
  ∃ εK : ℝ → ℝ,
    Tendsto εK (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∀ (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1)
      (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N),
    let kp : ℕ+ := ⟨k, Nat.lt_of_lt_of_le Nat.zero_lt_one hk.1⟩
    (∫ z, (∑ s : WalkSteps d N,
      if ω (kp, walkPositionAt hd s k hk.2) z ≤ K ∧
          polymerVisitProbability hd β (fun j => ω j z) k hk
            (walkPositionAt hd s k hk.2) ≤ u
      then polymerPathProbability hd β (fun j => ω j z) N s
      else 0) ∂P) ≤ εK u
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.small_visit_probability_disorder_bound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
