module

public import LeanPractice.PathOverlap.Internal.QuantitativeLoss.Scalar
public import LeanPractice.PathOverlap.Internal.CountableWeightedSums
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Tactic.Linarith

/-! Independence after omitting one summand, and integrability of the costs. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical

universe u v

namespace LeanPractice.PathOverlap.Internal.QuantitativeLoss
public section

variable {ι : Type v} {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω}
  {π : ι → ℝ} {Y : ι → Ω → ℝ} {Z : Ω → ℝ}

/-- Deleting one coordinate is almost surely the same as summing over its complement. -/
theorem indep_omitted [Countable ι] (hi : iIndepFun Y P) (hm : ∀ i, Integrable (Y i) P)
    (hs : ∀ᵐ z ∂P, HasSum (fun i => π i * Y i z) (Z z)) (i : ι) :
    IndepFun (Y i) (fun z => Z z - π i * Y i z) P := by
  let S : Set ι := {i}
  let j : S := ⟨i, rfl⟩
  let F : (↥(Sᶜ) → ℝ) → ℝ := fun y => ∑' k : ↥(Sᶜ), π k * y k
  have hF : Measurable F :=
    Measurable.tsum fun k => measurable_const.mul (measurable_pi_apply k)
  have h := hi.indepFun_set₀ (I := S) (J := Sᶜ) disjoint_compl_right
    (fun k => (hm k).aemeasurable)
  have h' : IndepFun (Y i) (fun z => F (fun k => Y k z)) P :=
    h.comp (measurable_pi_apply j) hF
  refine h'.congr Filter.EventuallyEq.rfl ?_
  filter_upwards [hs] with z hz
  have he := hz.summable.tsum_subtype_add_tsum_subtype_compl {i}
  rw [tsum_singleton i (fun k => π k * Y k z), hz.tsum_eq] at he
  exact eq_sub_of_add_eq (by rw [add_comm]; exact he)

theorem omitted_nonneg (hπ : ∀ i, 0 ≤ π i)
    (hp : ∀ᵐ z ∂P, ∀ i, 0 < Y i z)
    (hs : ∀ᵐ z ∂P, HasSum (fun i => π i * Y i z) (Z z)) (i : ι) :
    ∀ᵐ z ∂P, 0 ≤ Z z - π i * Y i z := by
  filter_upwards [hp, hs] with z hy hz
  apply sub_nonneg.mpr
  rw [← hz.tsum_eq]
  exact hz.summable.le_tsum i (fun k _ => mul_nonneg (hπ k) (hy k).le)

theorem cost_properties (hπ : ∀ i, 0 ≤ π i) (hs : HasSum π 1)
    (hp : ∀ i, ∀ᵐ z ∂P, 0 < Y i z) (hm : ∀ i, Integrable (Y i) P)
    (he : ∀ i, (∫ z, Y i z ∂P) = 1) :
    let cost := fun i => ∫ z, truncated (π i * Y i z) ∂P
    (∀ i, Integrable (fun z => truncated (π i * Y i z)) P) ∧
      (∀ i, 0 ≤ cost i) ∧ Summable cost := by
  let X : ι → Ω → ℝ := fun i z => π i * Y i z
  have hX (i : ι) : Integrable (X i) P := (hm i).const_mul (π i)
  have hn (i : ι) : ∀ᵐ z ∂P, 0 ≤ X i z :=
    (hp i).mono fun z hz => mul_nonneg (hπ i) hz.le
  have ht (i : ι) : Integrable (fun z => truncated (X i z)) P :=
    (hX i).mono_nonneg (((hX i).aemeasurable.pow_const 2).div
      (aemeasurable_const.add (hX i).aemeasurable)).aestronglyMeasurable
      ((hn i).mono fun z hz => truncated_nonneg hz) ((hn i).mono fun z hz => truncated_le hz)
  have hcost (i : ι) : 0 ≤ ∫ z, truncated (X i z) ∂P :=
    integral_nonneg_of_ae ((hn i).mono fun z hz => truncated_nonneg hz)
  refine ⟨ht, hcost, Summable.of_nonneg_of_le hcost (fun i => ?_) hs.summable⟩
  calc
    _ ≤ ∫ z, X i z ∂P := integral_mono_ae (ht i) (hX i) ((hn i).mono fun z hz => truncated_le hz)
    _ = π i := by unfold X; rw [integral_const_mul, he, mul_one]

theorem measurable_g : Measurable g :=
  (measurable_id.sub measurable_const).div (measurable_const.add measurable_id)

theorem measurable_small : Measurable small :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

theorem measurable_negLog : Measurable negLog :=
  measurable_const.max Real.measurable_log.neg

variable [IsProbabilityMeasure P]

theorem integrable_fluctuation (hm : Integrable Z P) (hp : ∀ᵐ z ∂P, 0 < Z z) :
    Integrable (fun z => fluctuation (Z z)) P :=
  (hm.sub (integrable_const (1 : ℝ))).mul_bdd
    (measurable_g.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
    (hp.mono fun _ hz => norm_g_le hz.le)

theorem integrable_small {A : Ω → ℝ} (hm : AEMeasurable A P) :
    Integrable (fun z => small (A z)) P :=
  (integrable_const (1 : ℝ)).mono_nonneg
    (measurable_small.comp_aemeasurable hm).aestronglyMeasurable
    (Eventually.of_forall fun z => small_nonneg (A z))
    (Eventually.of_forall fun z => small_le_one (A z))

end
end LeanPractice.PathOverlap.Internal.QuantitativeLoss
