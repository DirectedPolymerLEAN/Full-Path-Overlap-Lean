module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Scalar square-root and absorption estimates for the strict phase argument. -/
namespace LeanPractice.PathOverlap.Internal
public section

theorem sqrt_add_le_sum (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))).mpr
  have hx2 := Real.sq_sqrt hx
  have hy2 := Real.sq_sqrt hy
  have hm := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
  nlinarith only [hx2, hy2, hm]

theorem sqrt_product_young (x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    Real.sqrt (x * y) ≤ t * x + (1 / (4 * t)) * y := by
  let q := 1 / (4 * t)
  have hq : 0 ≤ q := div_nonneg zero_le_one (mul_nonneg (by norm_num) ht.le)
  have hc : 4 * t * q = 1 := by dsimp only [q]; field_simp [ht.ne']
  apply (Real.sqrt_le_left (add_nonneg (mul_nonneg ht.le hx) (mul_nonneg hq hy))).mpr
  calc
    x * y = 4 * t * q * x * y := by rw [hc, one_mul]
    _ ≤ (t * x + q * y) ^ 2 := by nlinarith only [sq_nonneg (t * x - q * y)]

theorem sqrt_truncated_square_bound (v A V U : ℝ) (hv : 0 ≤ v) (hV : 0 ≤ V)
    (h : v * A ≤ V - U) :
    Real.sqrt v * Real.sqrt A ≤ Real.sqrt V + Real.sqrt |U| := by
  have h' : v * A ≤ V + |U| := by linarith only [h, neg_le_abs U]
  have hs := Real.sqrt_le_sqrt h'
  rw [Real.sqrt_mul hv] at hs
  exact hs.trans (sqrt_add_le_sum V |U| hV (abs_nonneg U))

theorem realized_variation_bound (g ε v B B₀ A V L U : ℝ)
    (hε : 0 ≤ ε) (hv : 0 < v) (hB₀ : 0 ≤ B₀)
    (htrunc : v * A ≤ V - U)
    (hdrift : (g - ε) * V - (1 + ε) * A + L ≤ B - B₀) :
    (g - ε - (1 + ε) / v) * V ≤ B + |L| + ((1 + ε) / v) * |U| := by
  let q := (1 + ε) / v
  have hq : 0 ≤ q := div_nonneg (by linarith only [hε]) hv.le
  have hqv : q * v = 1 + ε := div_mul_cancel₀ _ hv.ne'
  have hA : (1 + ε) * A ≤ q * (V - U) := by
    calc
      _ = (q * v) * A := by rw [hqv]
      _ = q * (v * A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htrunc hq
  have hU := mul_le_mul_of_nonneg_left (neg_le_abs U) hq
  change (g - ε - q) * V ≤ B + |L| + q * |U|
  nlinarith only [hdrift, hA, hB₀, neg_le_abs L, hU]

theorem sqrt_realized_variation_bound (c V B q L U : ℝ)
    (hc : 0 ≤ c) (hB : 0 ≤ B) (hq : 0 ≤ q)
    (h : c * V ≤ B + |L| + q * |U|) :
    Real.sqrt c * Real.sqrt V ≤
      Real.sqrt B + Real.sqrt |L| + Real.sqrt q * Real.sqrt |U| := by
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul hc] at hs
  have h1 := sqrt_add_le_sum (B + |L|) (q * |U|)
    (add_nonneg hB (abs_nonneg L)) (mul_nonneg hq (abs_nonneg U))
  have h2 := sqrt_add_le_sum B |L| hB (abs_nonneg L)
  rw [Real.sqrt_mul hq] at h1
  exact hs.trans (h1.trans (add_le_add h2 le_rfl))


theorem exists_phase_absorption_constant (r s k κ w : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hk : 1 ≤ k) (hκ : 0 < κ) (hw : 0 < w) :
    ∃ C : ℝ, 0 < C ∧ ∀ a y b l u m h p : ℝ,
      0 ≤ l → 1 ≤ m →
      r * a ≤ y + u →
      s * y ≤ b + k * (l + u) →
      (∀ t : ℝ, 0 < t → l + u ≤ t * a + (κ / t) * m) →
      h ≤ 24 * (1 + y) → b ≤ w * p →
      (∀ t : ℝ, 0 < t → p ≤ t * h + (1 / (4 * t)) * m) → h ≤ C * m := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  let Y1 : ℝ := 2 / s
  let Y2 : ℝ := 2 * κ / r + 8 * k ^ 2 * κ / (r * s ^ 2)
  let D : ℝ := 24 * Y1 * w
  let E : ℝ := 24 * Y2
  let C : ℝ := 48 + D ^ 2 + 2 * E
  have hY1 : 0 < Y1 := div_pos (by norm_num) hs
  have hY2 : 0 < Y2 := by dsimp only [Y2]; positivity
  have hD : 0 < D := mul_pos (mul_pos (by norm_num) hY1) hw
  have hE : 0 < E := mul_pos (by norm_num) hY2
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro a y b l u m h p hl hm hfirst hsecond herrors hmax hpotential hproduct
  have hsmall := herrors (r / 2) (half_pos hr)
  have ha_half : (r / 2) * a ≤ y + (κ / (r / 2)) * m := by
    nlinarith only [hfirst, hsmall, hl]
  have ha : a ≤ (2 / r) * y + (4 * κ / r ^ 2) * m := by
    calc
      a ≤ (y + (κ / (r / 2)) * m) / (r / 2) :=
        (le_div_iff₀ (half_pos hr)).mpr (by nlinarith only [ha_half])
      _ = _ := by field_simp [hr.ne']; ring
  let t : ℝ := r * s / (4 * k)
  have ht : 0 < t := div_pos (mul_pos hr hs) (mul_pos (by norm_num) hk0)
  have herr := herrors t ht
  have hsub : s * y ≤ b + k * (t * ((2 / r) * y + (4 * κ / r ^ 2) * m) + (κ / t) * m) := by
    calc
      _ ≤ b + k * (l + u) := hsecond
      _ ≤ b + k * (t * a + (κ / t) * m) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left herr hk0.le)
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left ha ht.le) le_rfl) hk0.le)
  have hty : k * t * (2 / r) = s / 2 := by dsimp only [t]; field_simp [hr.ne', hk0.ne']; ring
  have hsub' : s * y ≤ b + (s / 2) * y + (k * t * (4 * κ / r ^ 2) + k * κ / t) * m := by
    calc
      _ ≤ _ := hsub
      _ = b + (k * t * (2 / r)) * y + (k * t * (4 * κ / r ^ 2) + k * κ / t) * m := by ring
      _ = _ := by rw [hty]
  have hy : y ≤ Y1 * b + Y2 * m := by
    calc
      y ≤ (b + (k * t * (4 * κ / r ^ 2) + k * κ / t) * m) / (s / 2) :=
        (le_div_iff₀ (half_pos hs)).mpr (by nlinarith only [hsub'])
      _ = _ := by
        dsimp only [Y1, Y2, t]
        field_simp [hr.ne', hs.ne', hk0.ne']
        ring
  have hbound : h ≤ 24 + D * p + E * m := by
    have hb := mul_le_mul_of_nonneg_left hpotential (mul_pos (by norm_num : (0 : ℝ) < 24) hY1).le
    calc
      h ≤ 24 * (1 + y) := hmax
      _ ≤ 24 * (1 + (Y1 * b + Y2 * m)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hy) (by norm_num)
      _ = 24 + (24 * Y1) * b + E * m := by dsimp only [E]; ring
      _ ≤ 24 + (24 * Y1) * (w * p) + E * m := by linarith only [hb]
      _ = _ := by dsimp only [D]; ring
  let δ : ℝ := 1 / (2 * D)
  have hδ : 0 < δ := div_pos zero_lt_one (mul_pos (by norm_num) hD)
  have hp := hproduct δ hδ
  have hscaled : h ≤ 24 + h / 2 + (D ^ 2 / 2 + E) * m := by
    calc
      _ ≤ 24 + D * p + E * m := hbound
      _ ≤ 24 + D * (δ * h + (1 / (4 * δ)) * m) + E * m := by
        have hmul := mul_le_mul_of_nonneg_left hp hD.le
        linarith only [hmul]
      _ = _ := by
        dsimp only [δ]
        field_simp [hD.ne']
        ring
  dsimp only [C]
  nlinarith only [hscaled, hm]

end
end LeanPractice.PathOverlap.Internal
