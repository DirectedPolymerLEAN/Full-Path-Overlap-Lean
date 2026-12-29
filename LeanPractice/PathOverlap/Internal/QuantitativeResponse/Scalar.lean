module

public import Mathlib.Probability.Moments.MGFAnalytic
import all LeanPractice.PathOverlap.Internal.ScalarResponse
import all LeanPractice.PathOverlap.Internal.WeightedSumLogDefect
import LeanPractice.PathOverlap.Internal.CountableWeightedSumLog
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost of a single restored coordinate

Use the two-copy identity of Li, Sun, Wei and Zhang, equation eq:twocopy.
The proof adapts this project's ScalarResponse and WeightedSumLogDefect.
On either side of the midpoint, restrict the second copy to the opposite
interval. Its normalized weight has a uniform lower bound. This controls
the cost directly on both sides, including arbitrarily large first weights.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace LeanPractice.PathOverlap.Internal.QuantitativeResponse
public section

theorem cgf_le_envelope {ν : Measure ℝ} [IsProbabilityMeasure ν] {β v : ℝ}
    (hβ : 0 ≤ β) (hβv : β ≤ v) (hi : β ∈ integrableExpSet id ν)
    (hv : v ∈ integrableExpSet id ν) : cgf id ν β ≤ 1 + mgf id ν v := by
  have hi' := integrable_of_mem_integrableExpSet hi
  have hv' := integrable_of_mem_integrableExpSet hv
  have hle (x : ℝ) : Real.exp (β * id x) ≤ 1 + Real.exp (v * id x) := by
    rcases le_total 0 (id x) with h | h
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβv h)).trans
        (le_add_of_nonneg_left zero_le_one)
    · exact (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hβ h)).trans
        (le_add_of_nonneg_right (Real.exp_nonneg _))
  have h : mgf id ν β ≤ 1 + mgf id ν v := by
    have he := integral_mono hi' ((integrable_const (1 : ℝ)).add hv') hle
    rw [integral_add' (integrable_const _) hv'] at he
    simp only [integral_const, probReal_univ, one_smul] at he
    exact he
  exact (Real.log_le_sub_one_of_pos (mgf_pos hi')).trans
    ((sub_le_self _ zero_le_one).trans h)

theorem integrable_cost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hi : Integrable X P) (hx : ∀ z, 0 ≤ X z) :
    Integrable (fun z => (X z) ^ 2 / (1 + X z)) P := by
  have hm := hi.aemeasurable
  refine hi.mono' ((hm.pow_const 2).div (aemeasurable_const.add hm)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have hz := hx z
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith only [hz]

-- Adapted from the preliminary calculation for the quantitative gap in this project.
private theorem kernel_bound {p x y A δ η l t s : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hx : 0 < x) (hl : 0 < l)
    (hlo : l ≤ y) (ha : 0 ≤ A) (ha2 : A ≤ 2)
    (hδ : 0 < δ) (hη : 0 < η) (hg : δ * (η * x) ≤ (t - s)*(x - y)) :
    (δ * η * l / (2 * (2 + l))) * ((p * x) ^ 2 / (1 + p * x)) ≤
      (t - s)*(x - y)*(p * x / (A + p * x))*(p * y / (A + p * y)) := by
  have hy := hl.trans_le hlo
  have low : p * l / (2 + l) ≤ p * y / (A + p * y) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      _ = p * l * A + p * y * (p * l) := by ring
      _ ≤ p * y * 2 + p * y * l := by
        have hpl := mul_le_of_le_one_left hl.le hp1
        gcongr
      _ = _ := by ring
  have major : p * x / (2 * (1 + p * x)) ≤ p * x / (A + p * x) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith only [ha2, mul_pos hp hx])
  have hg0 := (mul_pos hδ (mul_pos hη hx)).trans_le hg
  calc
    _ = δ * (η * x) * (p * x / (2 * (1 + p * x))) * (p * l / (2 + l)) := by field_simp
    _ ≤ _ := by gcongr

private theorem kernel_gap {ν : Measure ℝ} {r β δ x y : ℝ}
    (hr : 0 < r) (hβ : r ≤ β) (hδ : 0 < δ)
    (hsep : δ ≤ x - y ∨ δ ≤ y - x) :
    δ * ((1 - Real.exp (-(r * δ))) * siteWeight ν β x) ≤
      (x - y) * (siteWeight ν β x - siteWeight ν β y) := by
  have hβ₀ := hr.le.trans hβ
  have hη : 0 < 1 - Real.exp (-(r * δ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hr hδ)))
  have h (u v : ℝ) (huv : δ ≤ u - v) :
      δ * ((1 - Real.exp (-(r * δ))) * siteWeight ν β u) ≤
        (u - v) * (siteWeight ν β u - siteWeight ν β v) := by
    rw [siteWeight_sub, mul_comm (siteWeight ν β u)]
    have hw := siteWeight_pos ν β u
    have he := exp_gap_lower hβ hβ₀ hδ.le huv
    exact mul_le_mul huv (mul_le_mul_of_nonneg_right he hw.le)
      (mul_pos hη hw).le (hδ.le.trans huv)
  rcases hsep with hxy | hyx
  · exact h x y hxy
  · have hm : siteWeight ν β x ≤ siteWeight ν β y :=
      Real.exp_le_exp.mpr (sub_le_sub_right
        (mul_le_mul_of_nonneg_left (sub_nonneg.mp (hδ.le.trans hyx)) hβ₀) _)
    calc
      _ ≤ δ * ((1 - Real.exp (-(r * δ))) * siteWeight ν β y) := by gcongr
      _ ≤ _ := h y x hyx
      _ = _ := by ring

private theorem kernel_identity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {β p A : ℝ} (hi : β ∈ interior (integrableExpSet id ν))
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1) (hp : 0 < p) (ha : 0 ≤ A) :
    let Y := siteWeight ν β
    let q := responseMarginal Y p A
    (∀ x, Integrable (responseKernel Y q x) ν) ∧
      Integrable (fun x => ∫ y, responseKernel Y q x y ∂ν) ν ∧
      (∫ x, ∫ y, responseKernel Y q x y ∂ν ∂ν) =
        2 * (∫ x, (deriv (cgf id ν) β - x) * q x ∂ν) := by
  let Y := siteWeight ν β
  let q := responseMarginal Y p A
  have hβdom := interior_subset hi
  have hY := siteWeight_integrable ν β hβdom
  have hY₁ := siteWeight_integral_eq_one ν β hβdom
  have hXY : Integrable (fun x => x * Y x) ν := by
    have h := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hi 1
    simpa only [Y, siteWeight, Real.exp_sub, mul_div_assoc, id_eq, pow_one] using
      h.div_const (Real.exp (cgf id ν β))
  have hd : deriv (cgf id ν) β = ∫ x, x * Y x ∂ν := by
    rw [deriv_cgf hi]
    simp only [Y, siteWeight, Real.exp_sub, ← mul_div_assoc, id_eq]
    rw [integral_div, exp_cgf (integrable_of_mem_integrableExpSet hβdom)]
  have hYpos (x : ℝ) : 0 < Y x := siteWeight_pos _ _ _
  have hsum := add_pos_of_pos_of_nonneg hp ha
  have hq₀ (x : ℝ) : 0 ≤ q x := (responseMarginal_bounds hYpos hp.le ha hsum x).1
  have hq₁ (x : ℝ) : q x ≤ 1 := (responseMarginal_bounds hYpos hp.le ha hsum x).2
  have hmq : Measurable q := by
    have hm : Measurable Y := measurable_siteWeight ν β
    change Measurable (fun x => p * Y x / (A + p * Y x))
    fun_prop
  have hq : Integrable q ν :=
    (integrable_const (1 : ℝ)).mono' hmq.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hq₀ x)] using hq₁ x)
  have hXq : Integrable (fun x => x * q x) ν :=
    (integrable_id_of_second_moment_one ν hsecond).abs.mono'
      (measurable_id.mul hmq).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq₀ x)]
        exact mul_le_of_le_one_right (abs_nonneg x) (hq₁ x))
  rw [hd]
  exact responseKernel_integrals ν hY hY₁ hXY hq hXq
    (responseMarginal_cross hYpos hp.le ha hsum)

/-- The factor 2 − A has mean at least one after averaging over the omitted
sum A. For A above two only nonnegativity of the kernel is needed. -/
theorem scalar_cost_response (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (r v : ℝ) (hr : 0 < r) (hv : v ∈ integrableExpSet id ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ β ∈ Icc r v, β ∈ interior (integrableExpSet id ν) →
      ∀ p A : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ A →
      let X (x : ℝ) := p * Real.exp (β * x - cgf id ν β)
      (2 - A) * (c * (∫ x, (X x) ^ 2 / (1 + X x) ∂ν)) ≤
        ∫ x, (deriv (cgf id ν) β - x) * (X x / (A + X x)) ∂ν := by
  obtain ⟨a, b, ha, hb, hab⟩ := support_has_two_points ν hmean hsecond
  let δ := (b - a) / 4
  let m := (a + b) / 2
  let L := Ioo (a - δ) (a + δ)
  let R := Ioo (b - δ) (b + δ)
  let M := |a| + |b| + δ
  have hδ : 0 < δ := by dsimp [δ]; linarith only [hab]
  have hL : 0 < ν L := (Measure.mem_support_iff_forall a).1 ha L
    (Ioo_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ))
  have hR : 0 < ν R := (Measure.mem_support_iff_forall b).1 hb R
    (Ioo_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ))
  let u := min (ν.real L) (ν.real R)
  have hu : 0 < u := lt_min (ENNReal.toReal_pos hL.ne' (measure_ne_top ν L))
    (ENNReal.toReal_pos hR.ne' (measure_ne_top ν R))
  let l := Real.exp (v * (-M) - (1 + mgf id ν v))
  let η := 1 - Real.exp (-(r * δ))
  let D := δ * η * l / (2 * (2 + l))
  have hl : 0 < l := Real.exp_pos _
  have hη : 0 < η := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hr hδ)))
  have hD : 0 < D := by unfold D; positivity
  let c := u * D / 4
  refine ⟨c, by unfold c; positivity, ?_⟩
  intro β hβ hi p A hp hp1 hA
  rcases hp.eq_or_lt with hp | hp
  · subst p
    simp
  let Y := siteWeight ν β
  let q := responseMarginal Y p A
  let B (x : ℝ) := (p * Y x) ^ 2 / (1 + p * Y x)
  have hβ₀ := hr.le.trans hβ.1
  have hYpos (x : ℝ) : 0 < Y x := siteWeight_pos _ _ _
  have hm : Monotone Y := fun _ _ hxy =>
    Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left hxy hβ₀) _)
  have hlow (y : ℝ) (hy : -M ≤ y) : l ≤ Y y := by
    have hM : 0 ≤ M := by unfold M; positivity
    exact Real.exp_le_exp.mpr (sub_le_sub
      ((mul_le_mul_of_nonpos_right hβ.2 (neg_nonpos.mpr hM)).trans
        (mul_le_mul_of_nonneg_left hy hβ₀))
      (cgf_le_envelope hβ₀ hβ.2 (interior_subset hi) hv))
  have hq (x : ℝ) : 0 ≤ q x := (responseMarginal_bounds hYpos hp.le hA
    (add_pos_of_pos_of_nonneg hp hA) x).1
  have hμ (x y : ℝ) : 0 ≤ responseKernel Y q x y := responseKernel_nonneg hm hq x y
  obtain ⟨hInner, hOuter, hId⟩ := kernel_identity hi hsecond hp hA
  have hB (x : ℝ) : 0 ≤ B x := by
    have := hYpos x
    unfold B
    positivity
  have hpoint (x : ℝ) : (2 * (2 - A) * c) * B x ≤
      ∫ y, responseKernel Y q x y ∂ν := by
    by_cases hsmall : A ≤ 2
    · have hk (y : ℝ) (hy : -M ≤ y) (hs : δ ≤ x - y ∨ δ ≤ y - x) :
          D * B x ≤ responseKernel Y q x y :=
        kernel_bound hp hp1 (hYpos x) hl (hlow y hy) hA hsmall hδ hη
          (kernel_gap hr hβ.1 hδ hs)
      have hcoef : 2 * (2 - A) * c ≤ u * D := by
        unfold c
        linarith only [mul_nonneg hA (mul_pos hu hD).le]
      refine (mul_le_mul_of_nonneg_right hcoef (hB x)).trans ?_
      rw [mul_assoc]
      rcases le_total x m with hx | hx
      · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg hD.le (hB x))).trans
          (lower_integral_on measurableSet_Ioo (hInner x) (hμ x) ?_)
        intro y hy
        have hy' : b - δ < y := hy.1
        apply hk
        · dsimp only [M]
          linarith only [hy', neg_abs_le b, abs_nonneg a]
        · right
          dsimp only [m, δ] at hx hy' ⊢
          linarith only [hy', hx]
      · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_nonneg hD.le (hB x))).trans
          (lower_integral_on measurableSet_Ioo (hInner x) (hμ x) ?_)
        intro y hy
        have hy' : a - δ < y := hy.1
        have hy'' : y < a + δ := hy.2
        apply hk
        · dsimp only [M]
          linarith only [hy', neg_abs_le a, abs_nonneg b]
        · left
          dsimp only [m, δ] at hx hy'' ⊢
          linarith only [hy'', hx]
    · have hc : 0 ≤ c := by unfold c; positivity
      have hn := mul_nonpos_of_nonneg_of_nonpos (zero_le_two (α := ℝ))
        (sub_nonpos.mpr (le_of_not_ge hsmall))
      exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn hc)
        (hB x)).trans (integral_nonneg (hμ x))
  have hBint : Integrable B ν :=
    integrable_cost ((siteWeight_integrable ν β (interior_subset hi)).const_mul p)
      (fun x => mul_nonneg hp.le (hYpos x).le)
  have he := integral_mono (hBint.const_mul (2 * (2 - A) * c)) hOuter hpoint
  rw [integral_const_mul, hId] at he
  change (2 - A) * (c * (∫ x, B x ∂ν)) ≤
    ∫ x, (deriv (cgf id ν) β - x) * q x ∂ν
  linarith only [he]

end
end LeanPractice.PathOverlap.Internal.QuantitativeResponse
