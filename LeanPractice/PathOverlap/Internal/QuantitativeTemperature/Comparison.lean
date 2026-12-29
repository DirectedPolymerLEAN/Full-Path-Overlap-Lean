module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import LeanPractice.PathOverlap.Internal.ConditionalMean.DefectScalars
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Turn the estimate for the right derivative into a comparison on an interval.
The exponential factor allows use of the one-sided mean value inequality. -/

open Set Filter
open scoped Topology

namespace LeanPractice.PathOverlap.Internal.QuantitativeTemperature
public section

theorem weighted_right_comparison {F : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ico a b, ∃ m : ℝ, HasDerivWithinAt F m (Ioi x) x ∧ m ≤ k * F x) :
    Real.exp (-(k * (b - a))) * F b ≤ F a := by
  let w (t : ℝ) := Real.exp (-k * (t - a))
  have hw (x : ℝ) : HasDerivAt w (w x * -k) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const a).const_mul (-k)).exp
  have hcont : ContinuousOn (w * F) (Icc a b) :=
    (show Continuous w from continuous_iff_continuousAt.mpr
      fun x => (hw x).continuousAt).continuousOn.mul hc
  have ha : (w * F) a ≤ F a := by
    simp only [Pi.mul_apply, w, sub_self, mul_zero, Real.exp_zero, one_mul, le_refl]
  have hbound (x : ℝ) (hx : x ∈ Ico a b) (r : ℝ) (hr : 0 < r) :
      ∃ᶠ z in 𝓝[>] x, slope (w * F) x z < r := by
    obtain ⟨m, hm, hle⟩ := hd x hx
    have hdiff := (hw x).hasDerivWithinAt.mul hm.Ici_of_Ioi
    apply hdiff.liminf_right_slope_le
    apply lt_of_le_of_lt _ hr
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ w x from (Real.exp_pos _).le)
    linarith only [hmul]
  have h := image_le_of_liminf_slope_right_le_deriv_boundary
    (B := fun _ => F a) (B' := fun _ => 0) hcont ha continuousOn_const
    (fun x _ => hasDerivWithinAt_const x (Ici x) (F a)) hbound (right_mem_Icc.mpr hab)
  simpa only [Pi.mul_apply, w, neg_mul] using h

theorem linear_comparison {F : ℝ → ℝ} {a b k : ℝ} (hk : 0 < k)
    (hab : 0 < b - a) (hclose : b - a ≤ k⁻¹) (hF : F b ≤ 0)
    (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ico a b, ∃ m : ℝ, HasDerivWithinAt F m (Ioi x) x ∧ m ≤ k * F x) :
    1 - k / 2 * (b - a) ∈ Ioo (0 : ℝ) 1 ∧ (1 - k / 2 * (b - a)) * F b ≤ F a := by
  have hpos := mul_pos hk hab
  have hone : k * (b - a) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hclose hk.le).trans_eq (mul_inv_cancel₀ hk.ne')
  have hexp := ConditionalMean.half_le_one_sub_exp_neg (k * (b - a)) hpos.le hone
  refine ⟨⟨by linarith only [hone], by linarith only [hpos]⟩, ?_⟩
  exact (mul_le_mul_of_nonpos_right (by linarith only [hexp]) hF).trans
    (weighted_right_comparison (sub_pos.mp hab).le hc hd)

end
end LeanPractice.PathOverlap.Internal.QuantitativeTemperature
