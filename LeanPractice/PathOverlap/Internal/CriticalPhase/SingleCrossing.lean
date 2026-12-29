module

public import LeanPractice.PathOverlap.Internal.LowTemperature.SingleSiteTilt
import Mathlib.Tactic.Linarith

/-!
# A single crossing of two normalized exponential weights

At a crossing above one, clipping at one orders the two affine functions
pointwise. Below one, subtract the affine functions before comparing. Their
expectations agree by normalization. Both cases require only the two moments.
-/

open MeasureTheory ProbabilityTheory

namespace LeanPractice.PathOverlap.Internal.CriticalPhase
public section

private theorem integral_min_one_le_of_crossing (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (he : (∫ x, f x ∂ν) = ∫ x, g x ∂ν)
    (c : ℝ) (hm : Monotone f)
    (hl : ∀ x, x ≤ c → g x ≤ f x) (hr : ∀ x, c ≤ x → f x ≤ g x) :
    (∫ x, min 1 (g x) ∂ν) ≤ ∫ x, min 1 (f x) ∂ν := by
  have hf' : Integrable (fun x => min 1 (f x)) ν := (integrable_const _).inf hf
  have hg' : Integrable (fun x => min 1 (g x)) ν := (integrable_const _).inf hg
  rcases le_total 1 (f c) with h | h
  · apply integral_mono hg' hf'
    intro x
    rcases le_total x c with hx | hx
    · exact min_le_min_left _ (hl x hx)
    · change min 1 (g x) ≤ min 1 (f x)
      rw [min_eq_left (h.trans (hm hx))]
      exact min_le_left _ _
  · have hsub : (∫ x, min 1 (g x) - g x ∂ν) ≤ ∫ x, min 1 (f x) - f x ∂ν := by
      apply integral_mono (hg'.sub hg) (hf'.sub hf)
      intro x
      change min 1 (g x) - g x ≤ min 1 (f x) - f x
      rcases le_total x c with hx | hx
      · rw [min_eq_right ((hm hx).trans h), sub_self]
        exact sub_nonpos.mpr (min_le_right _ _)
      · rcases le_total 1 (f x) with hy | hy
        · rw [min_eq_left hy]
          exact sub_le_sub (min_le_left _ _) (hr x hx)
        · rw [min_eq_right hy, sub_self]
          exact sub_nonpos.mpr (min_le_right _ _)
    rw [integral_sub hg' hg, integral_sub hf' hf, he] at hsub
    exact (sub_le_sub_iff_right _).mp hsub

theorem integral_min_one_affine_exponential_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (es : Integrable (fun x : ℝ => Real.exp (s * x)) ν)
    (et : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (A B : ℝ) (ha : 0 ≤ A) :
    (∫ x, min 1 (A * Real.exp (t * x - cgf id ν t) + B) ∂ν) ≤
      ∫ x, min 1 (A * Real.exp (s * x - cgf id ν s) + B) ∂ν := by
  have hi {u : ℝ} (e : Integrable (fun x : ℝ => Real.exp (u * x)) ν) :
      Integrable (fun x => A * Real.exp (u * x - cgf id ν u) + B) ν :=
    ((LowTemperature.integrable_normalized_exponential ν e).const_mul A).add
      (integrable_const _)
  let c := (cgf id ν t - cgf id ν s) / (t - s)
  apply integral_min_one_le_of_crossing ν (hi es) (hi et) _ c
  · intro x y hxy
    exact add_le_add_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hxy hs) _)) ha) _
  · intro x hx
    have h := (le_div_iff₀ (sub_pos.mpr hst)).mp hx
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [h])) ha) _
  · intro x hx
    have h := (div_le_iff₀ (sub_pos.mpr hst)).mp hx
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [h])) ha) _
  · rw [integral_add ((LowTemperature.integrable_normalized_exponential ν es).const_mul A)
        (integrable_const B),
      integral_add ((LowTemperature.integrable_normalized_exponential ν et).const_mul A)
        (integrable_const B), integral_const_mul, integral_const_mul,
      LowTemperature.integral_normalized_exponential ν es,
      LowTemperature.integral_normalized_exponential ν et]

end
end LeanPractice.PathOverlap.Internal.CriticalPhase
