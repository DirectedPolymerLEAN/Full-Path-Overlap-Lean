module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Order.LeftRightNhds
import LeanPractice.PathOverlap.Internal.QuantitativeResponse.Scalar
import LeanPractice.PathOverlap.Internal.CountableWeightedSumLog
import all LeanPractice.PathOverlap.Internal.WeightedSumLogDefect
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integrating the response over an independent layer

Group the coordinates as in the project's PolymerMomentComparison.PairIndependence.
The omitted sum A and the remaining disorder have product law, so averaging
the scalar estimate uses only E A ≤ 1. In particular no second moment of the
exponential weight is required.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u v
namespace LeanPractice.PathOverlap.Internal
public section

open QuantitativeResponse

private theorem independent_omitted_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : ι → Ω → ℝ} (hind : iIndepFun ω P)
    (hm : ∀ i, AEMeasurable (ω i) P) (s : Finset ι) (i : ι) (hi : i ∉ s)
    (f : ι → ℝ → ℝ) (hf : ∀ j, Measurable (f j)) :
    IndepFun (fun z => ∑ j ∈ s, f j (ω j z)) (ω i) P := by
  let t : Finset ι := {i}
  let F (w : ↥s → ℝ) := ∑ j, f j.val (w j)
  let G (w : ↥t → ℝ) := w ⟨i, Finset.mem_singleton_self i⟩
  have hst : Disjoint s t := Finset.disjoint_singleton_right.mpr hi
  have hF : Measurable F :=
    Finset.measurable_sum _ fun j _ => (hf j.val).comp (measurable_pi_apply j)
  have hG : Measurable G := measurable_pi_apply _
  have h := (hind.indepFun_finset₀ s t hst hm).comp hF hG
  change IndepFun (fun z => ∑ j : ↥s, f j.val (ω j.val z)) (ω i) P at h
  have heq : (fun z => ∑ j : ↥s, f j.val (ω j.val z)) =
      (fun z => ∑ j ∈ s, f j (ω j z)) := by
    funext z
    exact Finset.sum_coe_sort s (fun j => f j (ω j z))
  rwa [heq] at h

private theorem average_response {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {A ω : Ω → ℝ} (hA : Integrable A P) (ha : ∀ z, 0 ≤ A z) (hA1 : (∫ z, A z ∂P) ≤ 1)
    (hind : IndepFun A ω P) (hlaw : IdentDistrib ω id P ν) (F : ℝ × ℝ → ℝ)
    (hm : Measurable F) (hi : Integrable (fun z => F (A z, ω z)) P)
    {K : ℝ} (hk : 0 ≤ K)
    (hpoint : ∀ a, 0 ≤ a → (2 - a) * K ≤ ∫ x, F (a, x) ∂ν) :
    K ≤ ∫ z, F (A z, ω z) ∂P := by
  have hd : IdentDistrib (fun z => (A z, ω z)) (Prod.map A id) P (P.prod ν) := by
    refine ⟨hA.aemeasurable.prodMk hlaw.aemeasurable_fst,
      hA.aemeasurable.prodMap hlaw.aemeasurable_snd, ?_⟩
    rw [hind.map_prod_eq_prod_map_map hA.aemeasurable hlaw.aemeasurable_fst,
      hlaw.map_eq, Measure.map_prod_map_of_aemeasurable P ν hA.aemeasurable hlaw.aemeasurable_snd]
  have hp : Integrable (fun z : Ω × ℝ => F (A z.1, z.2)) (P.prod ν) :=
    (hd.comp hm).integrable_snd hi
  have hleft : Integrable (fun z => 2 - A z) P := (integrable_const (2 : ℝ)).sub hA
  have hone : 1 ≤ ∫ z, 2 - A z ∂P := by
    rw [integral_sub (integrable_const _) hA, integral_const, probReal_univ, one_smul]
    linarith only [hA1]
  calc
    K ≤ (∫ z, 2 - A z ∂P) * K := le_mul_of_one_le_left hk hone
    _ = ∫ z, (2 - A z) * K ∂P := (integral_mul_const _ _).symm
    _ ≤ ∫ z, ∫ x, F (A z, x) ∂ν ∂P :=
      integral_mono (hleft.mul_const K) hp.integral_prod_left (fun z => hpoint (A z) (ha z))
    _ = ∫ z : Ω × ℝ, F (A z.1, z.2) ∂P.prod ν := (integral_prod _ hp).symm
    _ = ∫ z, F (A z, ω z) ∂P := (hd.comp hm).integral_eq.symm

private theorem integrable_response {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z ω : Ω → ℝ}
    (hX : Integrable X P) (hZ : Integrable Z P)
    (hx : ∀ z, 0 ≤ X z) (hz : ∀ z, 0 < Z z) (hle : ∀ z, X z ≤ Z z)
    (hω : Integrable ω P) (d : ℝ) :
    Integrable (fun z => (d - ω z) * (X z / Z z)) P := by
  have h : Integrable (fun z => d - ω z) P := (integrable_const d).sub hω
  refine h.abs.mono' (h.aemeasurable.mul
    (hX.aemeasurable.div hZ.aemeasurable)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (hx z) (hz z).le)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (hz z)).mpr (hle z))

/-- Uniform response bound for the cost of a finite layer. -/
theorem restored_layer_cost_le_response : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (_hmean : (∫ x, x ∂ν) = 0)
  (_hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (_hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (βmin βmax : ℝ) (_hmin : 0 < βmin) (_hmax : βmin ≤ βmax)
  (_hfin : βmax ∈ integrableExpSet id ν),
  ∃ C : ℝ, 0 < C ∧
    ∀ (β : ℝ) (_hβ : β ∈ Icc βmin βmax)
      (_hint : β ∈ interior (integrableExpSet id ν))
      (ι : Type v) [Fintype ι]
      (π : ι → ℝ) (_hπ : ∀ i, 0 ≤ π i) (_hsum : ∑ i, π i = 1)
      (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : ι → Ω → ℝ) (_hind : iIndepFun ω P)
      (_hlaw : ∀ i, IdentDistrib (ω i) id P ν),
    let X : ι → Ω → ℝ := fun i z => π i * Real.exp (β * ω i z - cgf id ν β)
    let Z : Ω → ℝ := fun z => ∑ i, X i z
    let Q : ι → Ω → ℝ := fun i z => X i z / Z z
    let B : ℝ := ∑ i, ∫ z, (X i z) ^ 2 / (1 + X i z) ∂P
    let L : Ω → ℝ := fun z => ∑ i, (deriv (cgf id ν) β - ω i z) * Q i z
    (∀ z, 0 < Z z) ∧
    (∀ i, Integrable (fun z => (X i z) ^ 2 / (1 + X i z)) P) ∧
    Integrable (fun z => Real.log (Z z)) P ∧ Integrable L P ∧
    B ≤ C * (∫ z, L z ∂P)
) := by
  intro ν _ hmean hsecond _ βmin βmax hmin _ hfin
  obtain ⟨c, hc, hscalar⟩ := scalar_cost_response ν hmean hsecond βmin βmax hmin hfin
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  intro β hβ hi ι _ π hπ hsum Ω _ P _ ω hind hlaw
  let Y := siteWeight ν β
  let X (i : ι) (z : Ω) := π i * Y (ω i z)
  let Z (z : Ω) := ∑ i, X i z
  let d := deriv (cgf id ν) β
  let R (i : ι) (z : Ω) := (d - ω i z) * (X i z / Z z)
  have hm : Measurable Y := measurable_siteWeight ν β
  have hY (x : ℝ) : 0 < Y x := siteWeight_pos ν β x
  have hXi (i : ι) : Integrable (X i) P :=
    (((hlaw i).comp hm).integrable_iff.mpr
      (siteWeight_integrable ν β (interior_subset hi))).const_mul (π i)
  have hXe (i : ι) : (∫ z, X i z ∂P) = π i := by
    have he : (∫ z, Y (ω i z) ∂P) = 1 :=
      ((hlaw i).comp hm).integral_eq.trans
        (siteWeight_integral_eq_one ν β (interior_subset hi))
    unfold X
    rw [integral_const_mul, he, mul_one]
  have hX (i : ι) (z : Ω) : 0 ≤ X i z := mul_nonneg (hπ i) (hY _).le
  have hXle (i : ι) (z : Ω) : X i z ≤ Z z :=
    Finset.single_le_sum (fun j _ => hX j z) (Finset.mem_univ i)
  have hZi : Integrable Z P := integrable_finsetSum _ fun i _ => hXi i
  obtain ⟨k, hk⟩ := exists_pos_of_hasSum_one hπ
    (show HasSum π 1 from hsum ▸ hasSum_fintype π)
  have hZ (z : Ω) : 0 < Z z := (mul_pos hk (hY _)).trans_le (hXle k z)
  have hR (i : ι) : Integrable (R i) P :=
    integrable_response (hXi i) hZi (hX i) hZ (hXle i)
      ((hlaw i).integrable_iff.mpr (integrable_id_of_second_moment_one ν hsecond)) d
  refine ⟨hZ, fun i => integrable_cost (hXi i) (hX i), ?_,
    integrable_finsetSum Finset.univ (f := R) (fun i _ => hR i), ?_⟩
  · have hlog : Integrable (fun z => Real.log (Y (ω k z))) P :=
      ((hlaw k).comp (Real.measurable_log.comp hm)).integrable_iff.mpr
        (integrable_log_normalized_exp ν hsecond β)
    exact integrable_log_of_pos_mul_le hk hZi hlog
      (Eventually.of_forall fun z => ⟨hY _, hZ z, hXle k z⟩)
  change (∑ i, ∫ z, (X i z) ^ 2 / (1 + X i z) ∂P) ≤ c⁻¹ * (∫ z, ∑ i, R i z ∂P)
  rw [le_inv_mul_iff₀ hc, Finset.mul_sum, integral_finsetSum _ (fun i _ => hR i)]
  apply Finset.sum_le_sum
  intro i _
  let s := Finset.univ.erase i
  let A (z : Ω) := ∑ j ∈ s, X j z
  have hA : Integrable A P := integrable_finsetSum _ fun j _ => hXi j
  have ha (z : Ω) : 0 ≤ A z := Finset.sum_nonneg fun j _ => hX j z
  have hA1 : (∫ z, A z ∂P) ≤ 1 := by
    unfold A
    rw [integral_finsetSum s (fun j _ => hXi j)]
    simp only [hXe]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun j _ _ => hπ j)).trans_eq hsum
  have hπ1 : π i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hπ j) (Finset.mem_univ i)).trans_eq hsum
  let W (x : ℝ) := π i * Y x
  have hW : Measurable W := measurable_const.mul hm
  have hI : IndepFun A (ω i) P :=
    independent_omitted_sum hind (fun j => (hlaw j).aemeasurable_fst)
      s i (Finset.notMem_erase i _) (fun j x => π j * Y x) (fun _ => measurable_const.mul hm)
  let F (w : ℝ × ℝ) := (d - w.2) * (W w.2 / (w.1 + W w.2))
  have hF : Measurable F := by unfold F; fun_prop
  have hsplit (z : Ω) : Z z = A z + X i z :=
    (Finset.sum_erase_add Finset.univ (fun j => X j z) (Finset.mem_univ i)).symm
  have heq : R i = fun z => F (A z, ω i z) := by
    funext z
    unfold R
    rw [hsplit]
  have hint : Integrable (fun z => F (A z, ω i z)) P := heq ▸ hR i
  have hcost : (∫ z, (X i z) ^ 2 / (1 + X i z) ∂P) =
      ∫ x, (W x) ^ 2 / (1 + W x) ∂ν :=
    ((hlaw i).comp ((hW.pow_const 2).div (measurable_const.add hW))).integral_eq
  have hpos : 0 ≤ ∫ x, (W x) ^ 2 / (1 + W x) ∂ν := by
    refine integral_nonneg (fun x => ?_)
    have hw : 0 ≤ W x := mul_nonneg (hπ i) (hY x).le
    positivity
  rw [hcost, heq]
  exact average_response hA ha hA1 hI (hlaw i) F hF hint (mul_nonneg hc.le hpos)
    (fun a h => hscalar β hβ hi (π i) a (hπ i) hπ1 h)

end
end LeanPractice.PathOverlap.Internal
