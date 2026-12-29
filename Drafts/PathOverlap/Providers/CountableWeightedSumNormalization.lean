module

public import LeanPractice.PathOverlap.Internal.CountableWeightedSums
public import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology
set_option linter.unusedVariables false
universe u v
namespace LeanPractice.PathOverlap.Internal

public section

public theorem weighted_sum_normalization_countable : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
  (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν)),
∀ (β : ℝ) (hβ : β ∈ Icc βmin βmax)
  (ι : Type v) [Countable ι]
  (π : ι → ℝ) (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : HasSum π (1 : ℝ))
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (Y : ι → Ω → ℝ)
  (hIndep : iIndepFun Y P)
  (hLaw : ∀ i, IdentDistrib (Y i)
    (fun x : ℝ => Real.exp (β * x - cgf id ν β)) P ν),
  let Z : Ω → ℝ := fun z => ∑' i, π i * Y i z
  let q : ι → Ω → ℝ := fun i z => π i * Y i z / Z z
  (∀ᵐ z ∂P,
    HasSum (fun i => π i * Y i z) (Z z) ∧
    0 < Z z ∧
    (∀ i, 0 ≤ q i z) ∧
    HasSum (fun i => q i z) (1 : ℝ) ∧
    Summable (fun i => (q i z) ^ 2) ∧
    (∑' i, (q i z) ^ 2) ≤ 1) ∧
  Integrable Z P ∧
  (∫ z, Z z ∂P) = 1 ∧
  Integrable (fun z => ∑' i, (q i z) ^ 2) P
) :=
by
  intro ν hν hmean hsecond hexp βmin βmax hmin hmax hI β hβ
    ι hι π hπ hsum Ω mΩ P hP Y hIndep hLaw
  have hβdom : β ∈ integrableExpSet id ν := interior_subset (hI hβ)
  have hYint (i : ι) : Integrable (Y i) P :=
    (hLaw i).integrable_iff.2 (normalized_exp_integrable ν β hβdom)
  have hYone (i : ι) : (∫ z, Y i z ∂P) = 1 :=
    (hLaw i).integral_eq.trans (integral_normalized_exp ν β hβdom)
  have hYpos : ∀ᵐ z ∂P, ∀ i, 0 < Y i z := by
    apply ae_all_iff.2
    intro i
    exact (hLaw i).symm.ae_mem_snd (t := Ioi 0) measurableSet_Ioi
      (Eventually.of_forall fun x : ℝ => Real.exp_pos (β * x - cgf id ν β))
  exact countable_weighted_sum_properties π hπ hsum P Y hYint hYone hYpos

end
end LeanPractice.PathOverlap.Internal
