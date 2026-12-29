-- FROZEN_ANCHOR_PREFIX_BEGIN
module
import Drafts.PathOverlap.Providers.PolymerVisitProbabilityConditionalSiteLaw

public import LeanPractice.PathOverlap.Frozen.Revised.PolymerVisitProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

open MeasureTheory ProbabilityTheory
open scoped Classical NNReal
universe u
namespace LeanPractice.PathOverlap
public section

theorem polymerVisitProbability_conditional_site_law : (
∀ (d : ℕ) (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (β : ℝ≥0) (_hβ : 0 < β) (N k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) (x : LatticeSite d),
  let j := ((⟨k, Nat.lt_of_lt_of_le Nat.zero_lt_one hk.1⟩ : ℕ+), x)
  let v := fun η => polymerVisitProbability hd β η k hk x
  let q := fun η t => v (Function.update η j t)
  let α := fun η => q η 0
  let m := fun η => ∫ t, q η t ∂ν
  let w := fun a t : ℝ => Real.exp ((β : ℝ) * t) / (1 - a + a * Real.exp ((β : ℝ) * t))
  (∀ η, α η = 0 ∧ ∀ t, q η t = 0) ∨
    ((∀ η, 0 < α η ∧ α η ≤ 1 ∧ Integrable (q η) ν ∧ 0 < m η ∧
       Integrable (w (α η)) ν ∧ 0 < (∫ t, w (α η) t ∂ν) ∧
       (∀ t, q η t / m η = w (α η) t / (∫ r, w (α η) r ∂ν)) ∧
       (∫ t, q η t / m η ∂ν) = 1) ∧
     ∀ (B : Set ℝ), MeasurableSet B →
       let K := fun η => ∫ t in B, q η t / m η ∂ν
       Measurable K ∧
         ∀ (A : Set ((ℕ+ × LatticeSite d) → ℝ)), MeasurableSet A →
           let ξ := fun z l => ω l z
           let outside := fun z => Function.update (ξ z) j 0
           (∫ z, if outside z ∈ A ∧ ω j z ∈ B then v (ξ z) else 0 ∂P) =
             ∫ z, if outside z ∈ A then v (ξ z) * K (outside z) else 0 ∂P)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.polymerVisitProbability_conditional_site_law
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
