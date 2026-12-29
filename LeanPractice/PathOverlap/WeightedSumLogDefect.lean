-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Independence.Basic
import LeanPractice.PathOverlap.Internal.WeightedSumLogDefect

/-! A formalisation of Lemma 3.4 of Path_Overlap_v3. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

universe u

namespace LeanPractice.PathOverlap

noncomputable section

set_option linter.unusedVariables false in
/-- Lemma 3.4 of Path_Overlap_v3. The constant is chosen before the temperature,
the probability vector, and the independent copies. -/
public theorem weighted_sum_log_defect :
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0)
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
    (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν))
    (ε : ℝ) (hε : 0 < ε),
    ∃ B : ℝ, 0 < B ∧
      ∀ (β : ℝ), β ∈ Icc βmin βmax →
      let Yβ : ℝ → ℝ := fun x => Real.exp (β * x - cgf id ν β)
      ∀ (n : ℕ) (π : Fin n → ℝ), (∀ i, 0 ≤ π i) → (∑ i, π i) = 1 →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : Fin n → Ω → ℝ),
        iIndepFun Y P →
        (∀ i, IdentDistrib (Y i) Yβ P ν) →
        let Z : Ω → ℝ := fun ω => ∑ i, π i * Y i ω
        let q : Fin n → Ω → ℝ := fun i ω => π i * Y i ω / Z ω
        0 ≤ -(∫ ω, Real.log (Z ω) ∂P) ∧
          -(∫ ω, Real.log (Z ω) ∂P) ≤ ε + B * (∫ ω, ∑ i, (q i ω) ^ 2 ∂P) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.weighted_sum_log_defect
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
