module

public import LeanPractice.PathOverlap.Internal.CountableWeightedSumLog
public import Mathlib.Probability.Independence.Basic
import Drafts.PathOverlap.Frozen.CountableWeightedSumNormalization

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology
set_option linter.unusedVariables false
universe u v
namespace LeanPractice.PathOverlap.Internal

public section

public theorem weighted_sum_log_integrable_countable : (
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
  Integrable (fun z => Real.log (Z z)) P
) :=
by
  intro ν hν hmean hsecond hexp βmin βmax hmin hmax hI β hβ
    ι hι π hπ hsum Ω mΩ P hP Y hIndep hLaw
  let Z : Ω → ℝ := fun z => ∑' i, π i * Y i z
  have hN := LeanPractice.PathOverlap.weighted_sum_normalization_countable
    ν hmean hsecond hexp βmin βmax hmin hmax hI β hβ ι π hπ hsum Ω P Y hIndep hLaw
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_hasSum_one hπ hsum
  have hlog : Integrable (fun z => Real.log (Y i₀ z)) P :=
    ((hLaw i₀).comp Real.measurable_log).integrable_iff.2
      (integrable_log_normalized_exp ν hsecond β)
  have hYpos : ∀ᵐ z ∂P, ∀ i, 0 < Y i z := by
    apply ae_all_iff.2
    intro i
    exact (hLaw i).symm.ae_mem_snd (t := Ioi 0) measurableSet_Ioi
      (Eventually.of_forall fun x : ℝ => Real.exp_pos (β * x - cgf id ν β))
  have hpos : ∀ᵐ z ∂P, 0 < Y i₀ z ∧ 0 < Z z ∧ π i₀ * Y i₀ z ≤ Z z := by
    filter_upwards [hN.1, hYpos] with z hz hYz
    refine ⟨hYz i₀, hz.2.1, ?_⟩
    exact (hz.1.summable.le_tsum i₀ (fun j _ => mul_nonneg (hπ j) (hYz j).le)).trans_eq
      hz.1.tsum_eq
  exact integrable_log_of_pos_mul_le hi₀ hN.2.1 hlog hpos

end
end LeanPractice.PathOverlap.Internal
