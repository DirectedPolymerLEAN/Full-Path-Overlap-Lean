-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.AuxiliaryFreeEnergies
public import LeanPractice.PathOverlap.Frozen.Revised.AuxiliaryIntervalPartitionFunction
public import LeanPractice.PathOverlap.RevisedDefinitions
public import LeanPractice.PathOverlap.IntervalDisorder
public import Mathlib.Topology.Order.LeftRightNhds
import Drafts.PathOverlap.Providers.AuxiliaryPathObservable

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap
public section

theorem auxiliary_path_interval_observable_upper : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0)
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (d : ℕ) (hd : 0 < d)
    (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (_hIndep : iIndepFun ω P)
    (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (β : AdmissibleTemperature ν),
    let b₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
    let f : ℝ → ℝ := auxiliaryFreeEnergy hd ν hmean hsecond hexp β
    ∃! r : ℝ,
      Tendsto (fun t : ℝ => (f t - f 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 r) ∧
      ∀ (η₀ ε : ℝ), η₀ ∈ Ioc (0 : ℝ) 1 → 0 < ε →
      let excess (N : ℕ+) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
          (hb : b ≤ N.val) (z : Ω) : ℝ :=
        ∑ s : WalkSteps d N.val,
          polymerPathProbability hd b₀ (fun j => ω j z) N.val s *
            max (pathIntervalDisorderAverage hd
              (fun j => boundedDisorderObservable (ω j z)) a b ha hab hb s
              - r - ε) 0
      (∀ (N : ℕ+) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
          (hb : b ≤ N.val),
        η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) →
        Integrable (excess N a b ha hab hb) P) ∧
      Tendsto
        (fun N : ℕ+ => sSup {q : ℝ |
          ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
            η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧
            q = ∫ z, excess N a b ha hab hb z ∂P})
        atTop (𝓝 (0 : ℝ))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.auxiliary_path_interval_observable_upper
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
