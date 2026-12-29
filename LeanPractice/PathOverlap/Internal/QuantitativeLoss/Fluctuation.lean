module

public import LeanPractice.PathOverlap.Internal.QuantitativeLoss.Moments
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Centering each summand against the omitted sum bounds the fluctuation
of the total using only first moments. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical

universe u v

namespace LeanPractice.PathOverlap.Internal.QuantitativeLoss
public section

variable {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {π : ι → ℝ} {Y : ι → Ω → ℝ} {Z : Ω → ℝ}

/-- The omitted sum is independent of the centered variable. Its term
has zero expectation, so it can be subtracted before the scalar estimate. -/
private theorem integral_centered_le {p : ℝ} {y A : Ω → ℝ}
    (hp : 0 ≤ p) (hy : ∀ᵐ z ∂P, 0 < y z)
    (hm : Integrable y P) (he : (∫ z, y z ∂P) = 1)
    (hi : IndepFun y A P) (ha : AEMeasurable A P) (hn : ∀ᵐ z ∂P, 0 ≤ A z)
    (hz : ∀ᵐ z ∂P, Z z = A z + p * y z)
    (hc : Integrable (fun z => truncated (p * y z)) P)
    (ht : Integrable (fun z => (p * y z - p) * g (Z z)) P) :
    (∫ z, (p * y z - p) * g (Z z) ∂P) ≤ 2 * ∫ z, truncated (p * y z) ∂P := by
  have hu : Integrable (fun z => p * y z - p) P :=
    (hm.const_mul p).sub (integrable_const p)
  have hv := (measurable_g.comp_aemeasurable ha).aestronglyMeasurable
  have huv : Integrable (fun z => (p * y z - p) * g (A z)) P :=
    hu.mul_bdd hv (hn.mono fun _ h => norm_g_le h)
  have hind : IndepFun (fun z => p * y z - p) (fun z => g (A z)) P :=
    hi.comp (show Measurable (fun x : ℝ => p * x - p) from
      (measurable_const.mul measurable_id).sub measurable_const) measurable_g
  have hzero : (∫ z, (p * y z - p) * g (A z) ∂P) = 0 := by
    rw [hind.integral_fun_mul_eq_mul_integral hu.aestronglyMeasurable hv,
      integral_sub (hm.const_mul p) (integrable_const p), integral_const_mul, he]
    simp
  rw [← sub_zero (∫ z, (p * y z - p) * g (Z z) ∂P), ← hzero, ← integral_sub ht huv,
    ← integral_const_mul]
  apply integral_mono_ae (ht.sub huv) (hc.const_mul _)
  filter_upwards [hy, hn, hz] with z hyz haz hzz
  change (p * y z - p) * g (Z z) - (p * y z - p) * g (A z) ≤ _
  rw [← mul_sub, ← mul_sub_one, hzz]
  exact centered_product_le p (y z) (A z) hp hyz.le haz

private theorem centered_norm_bound {p x z : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    ‖(x - p) * g z‖ ≤ x + p := by
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_g_le hz)).trans ?_
  simpa only [Real.norm_of_nonneg hx, Real.norm_of_nonneg hp] using norm_sub_le x p

theorem fluctuation_bound (hπ : ∀ i, 0 ≤ π i) (hs : HasSum π 1)
    (hi : iIndepFun Y P) (hp : ∀ᵐ z ∂P, ∀ i, 0 < Y i z)
    (hm : ∀ i, Integrable (Y i) P) (he : ∀ i, (∫ z, Y i z ∂P) = 1)
    (hsZ : ∀ᵐ z ∂P, HasSum (fun i => π i * Y i z) (Z z))
    (hZ : Integrable Z P) (hpos : ∀ᵐ z ∂P, 0 < Z z)
    (hc : ∀ i, Integrable (fun z => truncated (π i * Y i z)) P)
    (hcs : Summable (fun i => ∫ z, truncated (π i * Y i z) ∂P)) :
    (∫ z, fluctuation (Z z) ∂P) ≤ 2 * ∑' i, ∫ z, truncated (π i * Y i z) ∂P := by
  let T : ι → Ω → ℝ := fun i z => (π i * Y i z - π i) * g (Z z)
  have ht (i : ι) : Integrable (T i) P :=
    (((hm i).const_mul (π i)).sub (integrable_const (π i))).mul_bdd
      (measurable_g.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
      (hpos.mono fun _ hz => norm_g_le hz.le)
  have hnorm (i : ι) : (∫ z, ‖T i z‖ ∂P) ≤ π i + π i := by
    have hx := (hm i).const_mul (π i)
    calc
      _ ≤ ∫ z, π i * Y i z + π i ∂P := by
        apply integral_mono_ae (ht i).norm (hx.add (integrable_const _))
        filter_upwards [hp, hpos] with z hy hz
        exact centered_norm_bound (hπ i) (mul_nonneg (hπ i) (hy i).le) hz.le
      _ = _ := by
        rw [integral_add hx (integrable_const _), integral_const_mul, he]
        simp
  have hsum := Summable.of_nonneg_of_le (fun i => integral_nonneg (fun z => norm_nonneg _))
    hnorm (hs.add hs).summable
  have heq : (∫ z, fluctuation (Z z) ∂P) = ∫ z, ∑' i, T i z ∂P := by
    apply integral_congr_ae
    filter_upwards [hsZ] with z hz
    exact ((hz.sub hs).mul_right (g (Z z))).tsum_eq.symm
  rw [heq]
  refine hasSum_le (fun i => ?_) (hasSum_integral_of_summable_integral_norm ht hsum)
    (hcs.hasSum.mul_left 2)
  exact integral_centered_le (hπ i) (hp.mono fun _ hy => hy i) (hm i) (he i)
    (indep_omitted hi hm hsZ i)
    (hZ.sub ((hm i).const_mul (π i))).aemeasurable (omitted_nonneg hπ hp hsZ i)
    (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm) (hc i) (ht i)

end
end LeanPractice.PathOverlap.Internal.QuantitativeLoss
