module

public import Mathlib.Probability.Moments.MGFAnalytic
import all LeanPractice.PathOverlap.Internal.WeightedSumLogDefect
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace LeanPractice.PathOverlap.Internal

noncomputable section

private def responseMarginal (Y : ℝ → ℝ) (A C x : ℝ) : ℝ := A * Y x / (C + A * Y x)

private theorem denominator_pos {Y : ℝ → ℝ} {A C : ℝ} (hY : ∀ x, 0 < Y x)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hAC : 0 < A + C) (x : ℝ) :
    0 < C + A * Y x := by
  rcases hA.eq_or_lt with hz | ha
  · subst A
    simpa using hAC
  · exact add_pos_of_nonneg_of_pos hC (mul_pos ha (hY x))

private theorem responseMarginal_bounds {Y : ℝ → ℝ} {A C : ℝ} (hY : ∀ x, 0 < Y x)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hAC : 0 < A + C) (x : ℝ) :
    0 ≤ responseMarginal Y A C x ∧ responseMarginal Y A C x ≤ 1 := by
  have hp := denominator_pos hY hA hC hAC x
  exact ⟨div_nonneg (mul_nonneg hA (hY x).le) hp.le,
    (div_le_one hp).2 (le_add_of_nonneg_left hC)⟩

private theorem responseMarginal_mono {Y : ℝ → ℝ} {A C : ℝ} (hY : ∀ x, 0 < Y x)
    (hm : Monotone Y) (hA : 0 ≤ A) (hC : 0 ≤ C) (hAC : 0 < A + C) :
    Monotone (responseMarginal Y A C) := by
  intro x y hxy
  apply (div_le_div_iff₀ (denominator_pos hY hA hC hAC x)
    (denominator_pos hY hA hC hAC y)).2
  calc
    A * Y x * (C + A * Y y) = (A * C) * Y x + (A * Y x) * (A * Y y) := by ring
    _ ≤ (A * C) * Y y + (A * Y x) * (A * Y y) :=
      add_le_add (mul_le_mul_of_nonneg_left (hm hxy) (mul_nonneg hA hC)) le_rfl
    _ = A * Y y * (C + A * Y x) := by ring

private theorem responseMarginal_cross {Y : ℝ → ℝ} {A C : ℝ} (hY : ∀ x, 0 < Y x)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hAC : 0 < A + C) (x y : ℝ) :
    (Y x - Y y) * responseMarginal Y A C x * responseMarginal Y A C y =
      Y x * responseMarginal Y A C y - Y y * responseMarginal Y A C x := by
  let Dx := C + A * Y x
  let Dy := C + A * Y y
  have hx : Dx ≠ 0 := (denominator_pos hY hA hC hAC x).ne'
  have hy : Dy ≠ 0 := (denominator_pos hY hA hC hAC y).ne'
  change (Y x - Y y) * (A * Y x / Dx) * (A * Y y / Dy) =
    Y x * (A * Y y / Dy) - Y y * (A * Y x / Dx)
  field_simp [hx, hy]
  dsimp only [Dx, Dy]
  ring

private def responseKernel (Y q : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (x - y) * (Y x - Y y) * q x * q y

private theorem responseKernel_nonneg {Y q : ℝ → ℝ} (hm : Monotone Y)
    (hq : ∀ x, 0 ≤ q x) (x y : ℝ) : 0 ≤ responseKernel Y q x y := by
  unfold responseKernel
  refine mul_nonneg (mul_nonneg ?_ (hq x)) (hq y)
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hm h))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hm h))

private theorem integral_four_terms {ν : Measure ℝ} {f g h k : ℝ → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν) (hk : Integrable k ν) :
    Integrable (fun x => f x - g x - h x + k x) ν ∧
      (∫ x, f x - g x - h x + k x ∂ν) =
        (∫ x, f x ∂ν) - (∫ x, g x ∂ν) - (∫ x, h x ∂ν) + (∫ x, k x ∂ν) := by
  have hfg : Integrable (fun x => f x - g x) ν := hf.sub hg
  have hfgh : Integrable (fun x => f x - g x - h x) ν := hfg.sub hh
  refine ⟨hfgh.add hk, ?_⟩
  rw [integral_add hfgh hk, integral_sub hfg hh, integral_sub hf hg]

/-- Expanding the two-copy kernel separates it into four integrable products. -/
private theorem responseKernel_integrals (ν : Measure ℝ) {Y q : ℝ → ℝ}
    (hY : Integrable Y ν) (hY₁ : (∫ y, Y y ∂ν) = 1)
    (hXY : Integrable (fun x => x * Y x) ν)
    (hq : Integrable q ν) (hXq : Integrable (fun x => x * q x) ν)
    (hcross : ∀ x y, (Y x - Y y) * q x * q y = Y x * q y - Y y * q x) :
    (∀ x, Integrable (responseKernel Y q x) ν) ∧
      Integrable (fun x => ∫ y, responseKernel Y q x y ∂ν) ν ∧
      (∫ x, ∫ y, responseKernel Y q x y ∂ν ∂ν) =
        2 * (∫ x, ((∫ y, y * Y y ∂ν) - x) * q x ∂ν) := by
  let m := ∫ y, y * Y y ∂ν
  let a := ∫ y, q y ∂ν
  let b := ∫ y, y * q y ∂ν
  have hExpand (x y : ℝ) : responseKernel Y q x y =
      x * Y x * q y - Y x * (y * q y) - x * q x * Y y + q x * (y * Y y) := by
    unfold responseKernel
    calc
      (x - y) * (Y x - Y y) * q x * q y = (x - y) * ((Y x - Y y) * q x * q y) := by ring
      _ = _ := by rw [hcross]; ring
  have hInner (x : ℝ) : Integrable (responseKernel Y q x) ν ∧
      (∫ y, responseKernel Y q x y ∂ν) = x * Y x * a - Y x * b - x * q x + q x * m := by
    have h1 := hq.const_mul (x * Y x)
    have h2 := hXq.const_mul (Y x)
    have h3 := hY.const_mul (x * q x)
    have h4 := hXY.const_mul (q x)
    obtain ⟨hi, he⟩ := integral_four_terms h1 h2 h3 h4
    constructor
    · change Integrable (fun y => responseKernel Y q x y) ν
      simpa only [hExpand] using hi
    · simpa only [hExpand, integral_const_mul, hY₁, mul_one, a, b, m] using he
  have hOuter (x : ℝ) :
      (∫ y, responseKernel Y q x y ∂ν) = x * Y x * a - Y x * b - x * q x + q x * m :=
    (hInner x).2
  have h1 := hXY.mul_const a
  have h2 := hY.mul_const b
  have h4 := hq.mul_const m
  obtain ⟨hi, he⟩ := integral_four_terms h1 h2 hXq h4
  refine ⟨fun x => (hInner x).1, ?_, ?_⟩
  · simpa only [hOuter] using hi
  · simp only [integral_mul_const, hY₁, one_mul] at he
    simp_rw [hOuter, sub_mul]
    rw [he, integral_sub (hq.const_mul m) hXq, integral_const_mul]
    dsimp only [m, a, b]
    ring

private theorem support_has_two_points (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hm : (∫ x, x ∂ν) = 0) (h₂ : (∫ x, x ^ 2 ∂ν) = 1) :
    ∃ a b : ℝ, a ∈ ν.support ∧ b ∈ ν.support ∧ a < b := by
  obtain ⟨x, _, hx⟩ := Measure.nonempty_inter_support_of_pos
    (μ := ν) (s := univ) (by simp)
  by_contra h
  have he (y : ℝ) (hy : y ∈ ν.support) : y = x := by
    rcases lt_trichotomy y x with hlt | heq | hgt
    · exact (h ⟨y, x, hy, hx, hlt⟩).elim
    · exact heq
    · exact (h ⟨x, y, hx, hy, hgt⟩).elim
  have hae : ∀ᵐ y ∂ν, y = x := by
    filter_upwards [Measure.support_mem_ae (μ := ν)] with y hy
    exact he y hy
  have h0 : x = 0 := by
    rw [integral_congr_ae (show (fun y : ℝ => y) =ᵐ[ν] fun _ => x from hae)] at hm
    simpa using hm
  have hzero : (fun y : ℝ => y ^ 2) =ᵐ[ν] fun _ => (0 : ℝ) :=
    hae.mono fun y hy => by simp [hy, h0]
  rw [integral_congr_ae hzero] at h₂
  simp at h₂

private theorem lower_integral_on {ν : Measure ℝ} [IsFiniteMeasure ν] {s : Set ℝ}
    (hs : MeasurableSet s) {f : ℝ → ℝ} (hf : Integrable f ν) (hf₀ : ∀ x, 0 ≤ f x)
    {K : ℝ} (hK : ∀ x ∈ s, K ≤ f x) :
    ν.real s * K ≤ ∫ x, f x ∂ν := by
  rw [← smul_eq_mul, ← integral_indicator_const K hs]
  refine integral_mono ((integrable_const K).indicator hs) hf fun x => ?_
  by_cases hx : x ∈ s
  · simpa only [Set.indicator_of_mem hx] using hK x hx
  · simpa only [Set.indicator_of_notMem hx] using hf₀ x

private theorem siteWeight_sub (ν : Measure ℝ) (β x y : ℝ) :
    siteWeight ν β y - siteWeight ν β x =
      siteWeight ν β y * (1 - Real.exp (-(β * (y - x)))) := by
  have h : siteWeight ν β y * Real.exp (-(β * (y - x))) = siteWeight ν β x := by
    unfold siteWeight
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_sub, mul_one, h]

private theorem exp_gap_lower {βmin β δ x y : ℝ}
    (hβ : βmin ≤ β) (hβ₀ : 0 ≤ β) (hδ : 0 ≤ δ) (hxy : δ ≤ y - x) :
    1 - Real.exp (-(βmin * δ)) ≤ 1 - Real.exp (-(β * (y - x))) :=
  sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul hβ hxy hδ hβ₀))) _

/-- The uniform estimate in equation (3.4), with the constant chosen before the site
coefficients, the temperature, and the walk. -/
public theorem uniform_site_response (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hExp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
    (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν)) :
    ∃ c : ℝ, 0 < c ∧ ∀ β ∈ Icc βmin βmax,
      ∀ A C : ℝ, 0 ≤ A → 0 ≤ C → 0 < A + C →
      let Y (x : ℝ) := Real.exp (β * x - cgf id ν β)
      let q (x : ℝ) := A * Y x / (C + A * Y x)
      c * (∫ x, q x ^ 2 ∂ν) ≤ ∫ x, (deriv (cgf id ν) β - x) * q x ∂ν := by
  obtain ⟨a, b, ha, hb, hab⟩ := support_has_two_points ν hmean hsecond
  let δ := (b - a) / 4
  let m := (a + b) / 2
  let L := Ioo (a - δ) (a + δ)
  let R := Ioo (b - δ) (b + δ)
  let M := |a| + |b| + δ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hL : 0 < ν L := (Measure.mem_support_iff_forall a).1 ha L
    (Ioo_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ))
  have hR : 0 < ν R := (Measure.mem_support_iff_forall b).1 hb R
    (Ioo_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ))
  have hLr : 0 < ν.real L := ENNReal.toReal_pos hL.ne' (measure_ne_top ν L)
  have hRr : 0 < ν.real R := ENNReal.toReal_pos hR.ne' (measure_ne_top ν R)
  have hcont : ContinuousOn (fun t => siteWeight ν t (-M)) (Icc βmin βmax) := by
    unfold siteWeight
    exact ((continuous_id.mul continuous_const).continuousOn.sub
      ((analyticOnNhd_cgf (X := id) (μ := ν)).continuousOn.mono hI)).rexp
  obtain ⟨t₀, _, hOpt⟩ := isCompact_Icc.exists_isMinOn ⟨βmin, le_rfl, hmax.le⟩ hcont
  let K := siteWeight ν t₀ (-M)
  have hK : 0 < K := siteWeight_pos _ _ _
  let γ := 1 - Real.exp (-(βmin * δ))
  have hγ : 0 < γ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hmin hδ)))
  let D := δ * K * γ
  let p := min (ν.real L) (ν.real R)
  let c := p * D / 2
  have hD : 0 < D := mul_pos (mul_pos hδ hK) hγ
  have hp : 0 < p := lt_min hLr hRr
  refine ⟨c, div_pos (mul_pos hp hD) (by norm_num), ?_⟩
  intro β hβ A C hA hC hAC
  let Y := siteWeight ν β
  let q := responseMarginal Y A C
  change c * (∫ x, q x ^ 2 ∂ν) ≤ ∫ x, (deriv (cgf id ν) β - x) * q x ∂ν
  have hβ₀ : 0 ≤ β := hmin.le.trans hβ.1
  have hYpos (x : ℝ) : 0 < Y x := siteWeight_pos _ _ _
  have hYm : Monotone Y := fun _ _ hxy =>
    Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left hxy hβ₀) _)
  have hYlow (y : ℝ) (hy : -M ≤ y) : K ≤ Y y :=
    (hOpt hβ).trans (hYm hy)
  have hq₀ (x : ℝ) : 0 ≤ q x := (responseMarginal_bounds hYpos hA hC hAC x).1
  have hq₁ (x : ℝ) : q x ≤ 1 := (responseMarginal_bounds hYpos hA hC hAC x).2
  have hqm : Monotone q := responseMarginal_mono hYpos hYm hA hC hAC
  have hcross := responseMarginal_cross hYpos hA hC hAC
  have hμ (x y : ℝ) : 0 ≤ responseKernel Y q x y := responseKernel_nonneg hYm hq₀ x y
  have hβdom : β ∈ integrableExpSet id ν := interior_subset (hI hβ)
  have hY := siteWeight_integrable ν β hβdom
  have hY₁ := siteWeight_integral_eq_one ν β hβdom
  have hXY : Integrable (fun x => x * Y x) ν := by
    have hi := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (hI hβ) 1
    simpa only [Y, siteWeight, Real.exp_sub, mul_div_assoc, id_eq, pow_one] using
      hi.div_const (Real.exp (cgf id ν β))
  have hDeriv : deriv (cgf id ν) β = ∫ x, x * Y x ∂ν := by
    rw [deriv_cgf (hI hβ)]
    simp only [Y, siteWeight, Real.exp_sub, ← mul_div_assoc, id_eq]
    rw [integral_div, exp_cgf (integrable_of_mem_integrableExpSet hβdom)]
  have hmY := measurable_siteWeight ν β
  have hmq : Measurable q := by
    change Measurable (fun x => A * Y x / (C + A * Y x))
    fun_prop
  have hq : Integrable q ν :=
    (integrable_const (1 : ℝ)).mono' hmq.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hq₀ x)] using hq₁ x)
  have hX : Integrable (id : ℝ → ℝ) ν := by
    obtain ⟨a, ha, he⟩ := hExp
    refine (he.div_const a).mono' measurable_id.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    change |x| ≤ Real.exp (a * |x|) / a
    rw [le_div_iff₀ ha, mul_comm |x| a]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hXq : Integrable (fun x => x * q x) ν :=
    hX.abs.mono' (measurable_id.mul hmq).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq₀ x)]
        exact mul_le_of_le_one_right (abs_nonneg x) (hq₁ x))
  obtain ⟨hInner, hOuter, hFormula⟩ := responseKernel_integrals ν hY hY₁ hXY hq hXq hcross
  have hRight (x y : ℝ) (hx : x ≤ m) (hy : y ∈ R) :
      D * q x ^ 2 ≤ responseKernel Y q x y := by
    have hGap : δ ≤ y - x := by
      have hy' : b - δ < y := hy.1
      dsimp only [δ, m] at *
      linarith
    have hxy : x ≤ y := by linarith
    have hqx : 0 ≤ q x := hq₀ x
    have hqxy : q x ≤ q y := hqm hxy
    have hyM : -M ≤ y := by
      have hy' : b - δ < y := hy.1
      dsimp only [M]
      linarith [neg_abs_le b, abs_nonneg a]
    have hgapY : K * γ ≤ Y y - Y x := by
      change K * γ ≤ siteWeight ν β y - siteWeight ν β x
      rw [siteWeight_sub]
      exact mul_le_mul (hYlow y hyM) (exp_gap_lower hβ.1 hβ₀ hδ.le hGap) hγ.le (hYpos y).le
    calc
      D * q x ^ 2 = δ * (K * γ) * q x * q x := by dsimp [D]; ring
      _ ≤ (y - x) * (Y y - Y x) * q x * q y := by
        have hGap₀ : 0 ≤ y - x := sub_nonneg.mpr hxy
        have hYGap₀ : 0 ≤ Y y - Y x := sub_nonneg.mpr (hYm hxy)
        gcongr
      _ = responseKernel Y q x y := by unfold responseKernel; ring
  have hLeft (x y : ℝ) (hx : m < x) (hy : y ∈ L) :
      D * q x ^ 2 ≤ responseKernel Y q x y := by
    have hGap : δ ≤ x - y := by
      have hy' : y < a + δ := hy.2
      dsimp only [δ, m] at *
      linarith
    have hyx : y ≤ x := by linarith
    have hyM : -M ≤ y := by
      have hy' : a - δ < y := hy.1
      dsimp only [M]
      linarith [neg_abs_le a, abs_nonneg b]
    have hRatio : Y y * q x ≤ Y x * q y := by
      apply sub_nonneg.mp
      rw [← hcross]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hYm hyx)) (hq₀ x)) (hq₀ y)
    have hExpGap := exp_gap_lower hβ.1 hβ₀ hδ.le hGap
    have hqx : 0 ≤ q x := hq₀ x
    have hExpGap₀ : 0 ≤ 1 - Real.exp (-(β * (x - y))) := hγ.le.trans hExpGap
    have hxy₀ : 0 ≤ x - y := sub_nonneg.mpr hyx
    have hGapWeight : K * q x ≤ Y x * q y :=
      (mul_le_mul_of_nonneg_right (hYlow y hyM) (hq₀ x)).trans hRatio
    calc
      D * q x ^ 2 = δ * γ * q x * (K * q x) := by dsimp [D]; ring
      _ ≤ (x - y) * (1 - Real.exp (-(β * (x - y)))) * q x * (Y x * q y) := by
        gcongr
      _ = responseKernel Y q x y := by
        unfold responseKernel
        have hEq : Y x - Y y = Y x * (1 - Real.exp (-(β * (x - y)))) :=
          siteWeight_sub ν β y x
        rw [hEq]
        ring
  have hpoint (x : ℝ) : (2 * c) * q x ^ 2 ≤ ∫ y, responseKernel Y q x y ∂ν := by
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
  rw [hDeriv]
  linarith only [he]

end
end LeanPractice.PathOverlap.Internal
