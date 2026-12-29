module

public import LeanPractice.PathOverlap.Internal.AuxiliaryOneSite
import Drafts.PathOverlap.Frozen.AuxiliaryWeightLogDifference
import Drafts.PathOverlap.Frozen.AuxiliaryNormalizedWeightUniformBounds
import LeanPractice.PathOverlap.Internal.BoundedDisorderGeometry
import all LeanPractice.PathOverlap.Internal.ScalarResponse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform two-copy response estimate for the bounded perturbation. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

private noncomputable def observableResponseKernel (Y q : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (boundedDisorderObservable x - boundedDisorderObservable y) * (Y x - Y y) * q x * q y

private theorem observableResponseKernel_nonneg {Y q : ℝ → ℝ} (hm : Monotone Y)
    (hq : ∀ x, 0 ≤ q x) (x y : ℝ) : 0 ≤ observableResponseKernel Y q x y := by
  unfold observableResponseKernel
  refine mul_nonneg (mul_nonneg ?_ (hq x)) (hq y)
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (strictMono_boundedDisorderObservable.monotone h)) (sub_nonpos.mpr (hm h))
  · exact mul_nonneg (sub_nonneg.mpr (strictMono_boundedDisorderObservable.monotone h))
      (sub_nonneg.mpr (hm h))

private theorem observableResponseKernel_integrals (ν : Measure ℝ) {Y q : ℝ → ℝ}
    (hY : Integrable Y ν) (hY₁ : (∫ y, Y y ∂ν) = 1)
    (hHY : Integrable (fun x => boundedDisorderObservable x * Y x) ν)
    (hq : Integrable q ν) (hHq : Integrable (fun x => boundedDisorderObservable x * q x) ν)
    (hcross : ∀ x y, (Y x - Y y) * q x * q y = Y x * q y - Y y * q x) :
    (∀ x, Integrable (observableResponseKernel Y q x) ν) ∧
      Integrable (fun x => ∫ y, observableResponseKernel Y q x y ∂ν) ν ∧
      (∫ x, ∫ y, observableResponseKernel Y q x y ∂ν ∂ν) =
        2 * (∫ x, ((∫ y, boundedDisorderObservable y * Y y ∂ν) -
          boundedDisorderObservable x) * q x ∂ν) := by
  let m := ∫ y, boundedDisorderObservable y * Y y ∂ν
  let a := ∫ y, q y ∂ν
  let b := ∫ y, boundedDisorderObservable y * q y ∂ν
  have hExpand (x y : ℝ) : observableResponseKernel Y q x y =
      boundedDisorderObservable x * Y x * q y -
        Y x * (boundedDisorderObservable y * q y) -
        boundedDisorderObservable x * q x * Y y +
        q x * (boundedDisorderObservable y * Y y) := by
    unfold observableResponseKernel
    calc
      _ = (boundedDisorderObservable x - boundedDisorderObservable y) *
          ((Y x - Y y) * q x * q y) := by ring
      _ = _ := by rw [hcross]; ring
  have hInner (x : ℝ) : Integrable (observableResponseKernel Y q x) ν ∧
      (∫ y, observableResponseKernel Y q x y ∂ν) =
        boundedDisorderObservable x * Y x * a - Y x * b -
          boundedDisorderObservable x * q x + q x * m := by
    have h1 := hq.const_mul (boundedDisorderObservable x * Y x)
    have h2 := hHq.const_mul (Y x)
    have h3 := hY.const_mul (boundedDisorderObservable x * q x)
    have h4 := hHY.const_mul (q x)
    obtain ⟨hi, he⟩ := integral_four_terms h1 h2 h3 h4
    constructor
    · change Integrable (fun y => observableResponseKernel Y q x y) ν
      simpa only [hExpand] using hi
    · simpa only [hExpand, integral_const_mul, hY₁, mul_one, a, b, m] using he
  have hOuter (x : ℝ) : (∫ y, observableResponseKernel Y q x y ∂ν) =
      boundedDisorderObservable x * Y x * a - Y x * b -
        boundedDisorderObservable x * q x + q x * m := (hInner x).2
  obtain ⟨hi, he⟩ := integral_four_terms (hHY.mul_const a) (hY.mul_const b) hHq (hq.mul_const m)
  refine ⟨fun x => (hInner x).1, ?_, ?_⟩
  · simpa only [hOuter] using hi
  · simp only [integral_mul_const, hY₁, one_mul] at he
    simp_rw [hOuter, sub_mul]
    rw [he, integral_sub (hq.const_mul m) hHq, integral_const_mul]
    dsimp only [m, a, b]
    ring

private theorem positive_sub_log_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b = a * (1 - Real.exp (-(Real.log a - Real.log b))) := by
  rw [neg_sub, Real.exp_sub, Real.exp_log hb, Real.exp_log ha]
  field_simp

/-- The constant is chosen before the perturbation coefficient and the site coefficients. -/
theorem uniform_auxiliary_site_response (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (β : AdmissibleTemperature ν) (τ : ℝ) (hτ : 0 < τ) (hτβ : τ < β.val) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (-τ) τ,
      ∀ A C : ℝ, 0 ≤ A → 0 ≤ C → 0 < A + C →
      let Y := auxiliaryNormalizedWeight ν β t
      let q (x : ℝ) := A * Y x / (C + A * Y x)
      c * (∫ x, q x ^ 2 ∂ν) ≤
        ∫ x, ((∫ y, boundedDisorderObservable y * Y y ∂ν) - boundedDisorderObservable x) * q x ∂ν := by
  obtain ⟨a, b, ha, hb, hab⟩ := support_has_two_points ν hmean hsecond
  let δ := (b - a) / 4
  let m := (a + b) / 2
  let L := Ioo (a - δ) (a + δ)
  let R := Ioo (b - δ) (b + δ)
  let M := |a| + |b| + δ
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hL : 0 < ν L := (Measure.mem_support_iff_forall a).1 ha L
    (Ioo_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ))
  have hR : 0 < ν R := (Measure.mem_support_iff_forall b).1 hb R
    (Ioo_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ))
  have hLr : 0 < ν.real L := ENNReal.toReal_pos hL.ne' (measure_ne_top ν L)
  have hRr : 0 < ν.real R := ENNReal.toReal_pos hR.ne' (measure_ne_top ν R)
  let η := min (boundedDisorderObservable (b - δ) - boundedDisorderObservable m)
    (boundedDisorderObservable m - boundedDisorderObservable (a + δ))
  have hη : 0 < η := by
    apply lt_min
    · apply sub_pos.2 (strictMono_boundedDisorderObservable _)
      dsimp only [m, δ]; linarith
    · apply sub_pos.2 (strictMono_boundedDisorderObservable _)
      dsimp only [m, δ]; linarith
  let K := Real.exp (-2 * τ) * auxiliaryNormalizedWeight ν β 0 (-M)
  have hK : 0 < K := mul_pos (Real.exp_pos _) (auxiliaryNormalizedWeight_pos ν β 0 (-M))
  let γ := 1 - Real.exp (-((β.val - τ) * δ))
  have hγ : 0 < γ := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (mul_pos (sub_pos.2 hτβ) hδ)))
  let D := η * K * γ
  let p := min (ν.real L) (ν.real R)
  let c := p * D / 2
  have hD : 0 < D := mul_pos (mul_pos hη hK) hγ
  have hp : 0 < p := lt_min hLr hRr
  refine ⟨c, div_pos (mul_pos hp hD) (by norm_num), ?_⟩
  intro t ht A C hA hC hAC
  let Y := auxiliaryNormalizedWeight ν β t
  let q := responseMarginal Y A C
  change c * (∫ x, q x ^ 2 ∂ν) ≤
    ∫ x, ((∫ y, boundedDisorderObservable y * Y y ∂ν) - boundedDisorderObservable x) * q x ∂ν
  have hYpos (x : ℝ) : 0 < Y x := auxiliaryNormalizedWeight_pos ν β t x
  have hloggap (x y : ℝ) (hxy : x < y) :
      (β.val - τ) * (y - x) ≤ Real.log (Y y) - Real.log (Y x) :=
    (LeanPractice.PathOverlap.auxiliary_normalized_weight_log_difference_lower_bound
      ν β τ hτ hτβ t ht y x hxy).1
  have hYm : Monotone Y := by
    intro x y hxy
    rcases hxy.eq_or_lt with he | hlt
    · exact (congrArg Y he).le
    · apply (Real.log_le_log_iff (hYpos x) (hYpos y)).1
      have hg := hloggap x y hlt
      have hp' : 0 < (β.val - τ) * (y - x) := mul_pos (sub_pos.2 hτβ) (sub_pos.2 hlt)
      linarith only [hg, hp']
  have hYlow (y : ℝ) (hy : -M ≤ y) : K ≤ Y y := by
    have hbase : auxiliaryNormalizedWeight ν β 0 (-M) ≤ auxiliaryNormalizedWeight ν β 0 y := by
      apply Real.exp_le_exp.2
      simpa only [zero_mul, add_zero] using
        sub_le_sub_right (mul_le_mul_of_nonneg_left hy β.property.1.le) _
    exact (mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le).trans
      (LeanPractice.PathOverlap.auxiliary_normalized_weight_uniform_bounds ν β τ hτ hτβ t ht y).1
  have hExpGap (x y : ℝ) (hGap : δ ≤ y - x) :
      γ ≤ 1 - Real.exp (-(Real.log (Y y) - Real.log (Y x))) := by
    have hxy : x < y := by linarith only [hGap, hδ]
    apply sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg _))
    exact (mul_le_mul_of_nonneg_left hGap (sub_pos.2 hτβ).le).trans (hloggap x y hxy)
  have hq₀ (x : ℝ) : 0 ≤ q x := (responseMarginal_bounds hYpos hA hC hAC x).1
  have hq₁ (x : ℝ) : q x ≤ 1 := (responseMarginal_bounds hYpos hA hC hAC x).2
  have hqm : Monotone q := responseMarginal_mono hYpos hYm hA hC hAC
  have hcross := responseMarginal_cross hYpos hA hC hAC
  have hμ (x y : ℝ) : 0 ≤ observableResponseKernel Y q x y :=
    observableResponseKernel_nonneg hYm hq₀ x y
  have hY := integrable_auxiliaryNormalizedWeight ν β t
  have hY₁ := integral_auxiliaryNormalizedWeight ν β t
  have hHY := integrable_boundedDisorderObservable_mul_auxiliaryNormalizedWeight ν β t
  have hmY : Measurable Y := by
    change Measurable (fun x => Real.exp (β.val * x + t * boundedDisorderObservable x -
      auxiliaryAnnealedFreeEnergy ν β t))
    exact (((measurable_id.const_mul β.val).add
      (continuous_boundedDisorderObservable.measurable.const_mul t)).sub_const _).exp
  have hmq : Measurable q := by
    change Measurable (fun x => A * Y x / (C + A * Y x))
    fun_prop
  have hq : Integrable q ν :=
    (integrable_const (1 : ℝ)).mono' hmq.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hq₀ x)] using hq₁ x)
  have hHq : Integrable (fun x => boundedDisorderObservable x * q x) ν :=
    (integrable_const (1 : ℝ)).mono'
      (continuous_boundedDisorderObservable.measurable.mul hmq).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq₀ x)]
        exact (mul_le_mul_of_nonneg_right (abs_boundedDisorderObservable_le_one x) (hq₀ x)).trans
          (by simpa only [one_mul] using hq₁ x))
  obtain ⟨hInner, hOuter, hFormula⟩ := observableResponseKernel_integrals ν hY hY₁ hHY hq hHq hcross
  have hRight (x y : ℝ) (hx : x ≤ m) (hy : y ∈ R) :
      D * q x ^ 2 ≤ observableResponseKernel Y q x y := by
    have hGap : δ ≤ y - x := by
      have hy' : b - δ < y := hy.1
      dsimp only [δ, m] at *
      linarith
    have hxy : x ≤ y := by linarith only [hGap, hδ]
    have hHGap : η ≤ boundedDisorderObservable y - boundedDisorderObservable x := by
      have h1 := strictMono_boundedDisorderObservable.monotone (le_of_lt hy.1)
      have h2 := strictMono_boundedDisorderObservable.monotone hx
      exact (min_le_left _ _).trans (sub_le_sub h1 h2)
    have hqx : 0 ≤ q x := hq₀ x
    have hqxy : q x ≤ q y := hqm hxy
    have hyM : -M ≤ y := by
      have hy' : b - δ < y := hy.1
      dsimp only [M]
      linarith [neg_abs_le b, abs_nonneg a]
    have hgapY : K * γ ≤ Y y - Y x := by
      rw [positive_sub_log_ratio (hYpos y) (hYpos x)]
      exact mul_le_mul (hYlow y hyM) (hExpGap x y hGap) hγ.le (hYpos y).le
    calc
      D * q x ^ 2 = η * (K * γ) * q x * q x := by dsimp only [D]; ring
      _ ≤ (boundedDisorderObservable y - boundedDisorderObservable x) *
          (Y y - Y x) * q x * q y := by
        have hHGap₀ := hη.le.trans hHGap
        have hYGap₀ := (mul_pos hK hγ).le.trans hgapY
        gcongr
      _ = observableResponseKernel Y q x y := by unfold observableResponseKernel; ring
  have hLeft (x y : ℝ) (hx : m < x) (hy : y ∈ L) :
      D * q x ^ 2 ≤ observableResponseKernel Y q x y := by
    have hGap : δ ≤ x - y := by
      have hy' : y < a + δ := hy.2
      dsimp only [δ, m] at *
      linarith
    have hyx : y ≤ x := by linarith only [hGap, hδ]
    have hHGap : η ≤ boundedDisorderObservable x - boundedDisorderObservable y := by
      have h1 := strictMono_boundedDisorderObservable.monotone hx.le
      have h2 := strictMono_boundedDisorderObservable.monotone hy.2.le
      exact (min_le_right _ _).trans (sub_le_sub h1 h2)
    have hyM : -M ≤ y := by
      have hy' : a - δ < y := hy.1
      dsimp only [M]
      linarith [neg_abs_le a, abs_nonneg b]
    have hRatio : Y y * q x ≤ Y x * q y := by
      apply sub_nonneg.mp
      rw [← hcross]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hYm hyx)) (hq₀ x)) (hq₀ y)
    have hExpGap' := hExpGap y x hGap
    have hqx : 0 ≤ q x := hq₀ x
    have hExpGap₀ := hγ.le.trans hExpGap'
    have hHGap₀ := hη.le.trans hHGap
    have hGapWeight : K * q x ≤ Y x * q y :=
      (mul_le_mul_of_nonneg_right (hYlow y hyM) (hq₀ x)).trans hRatio
    calc
      D * q x ^ 2 = η * γ * q x * (K * q x) := by dsimp only [D]; ring
      _ ≤ (boundedDisorderObservable x - boundedDisorderObservable y) *
          (1 - Real.exp (-(Real.log (Y x) - Real.log (Y y)))) * q x * (Y x * q y) := by
        gcongr
      _ = observableResponseKernel Y q x y := by
        unfold observableResponseKernel
        rw [positive_sub_log_ratio (hYpos x) (hYpos y)]
        ring
  have hpoint (x : ℝ) : (2 * c) * q x ^ 2 ≤ ∫ y, observableResponseKernel Y q x y ∂ν := by
    have hconst : (2 * c) * q x ^ 2 = p * (D * q x ^ 2) := by dsimp only [c]; ring
    rw [hconst]
    by_cases hx : x ≤ m
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg hD.le (sq_nonneg _))).trans
        (lower_integral_on measurableSet_Ioo (hInner x) (hμ x) fun y hy => hRight x y hx hy)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_nonneg hD.le (sq_nonneg _))).trans
        (lower_integral_on measurableSet_Ioo (hInner x) (hμ x) fun y hy => hLeft x y (lt_of_not_ge hx) hy)
  have hq2 : Integrable (fun x => q x ^ 2) ν :=
    (integrable_const (1 : ℝ)).mono' (hmq.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (hq₀ x) (hq₁ x))
  have he := integral_mono (hq2.const_mul (2 * c)) hOuter hpoint
  rw [integral_const_mul, hFormula] at he
  linarith only [he]

end
end LeanPractice.PathOverlap.Internal
