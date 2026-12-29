module

public import LeanPractice.PathOverlap.Internal.TwoStepTilt.ChangeOfMeasureMoment
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Uniform small-tilt bound for the pair moment

The two real powers have cancelling first derivatives at zero. Taylor's
theorem on the fixed interval [0, 1/2] therefore gives a quadratic bound,
with its constant chosen before the tilt varies. This formalizes the
second-order estimate after Birkner--Sun (2010), equation (4.14).
The Taylor and real-power differentiation APIs are imported from Mathlib.
-/

open Set
namespace LeanPractice.PathOverlap.Internal
public section

theorem twoStepTiltPairPowerMean_zero {d : ℕ} (hd : 0 < d) (q : ℝ) :
    twoStepTiltPairPowerMean d q 0 = 1 := by
  unfold twoStepTiltPairPowerMean
  simp only [add_zero, sub_zero, Real.one_rpow]
  have hn : 2 * (d : ℝ) - 2 + 1 + 1 = 2 * (d : ℝ) := by ring
  rw [hn, div_self (by positivity : 2 * (d : ℝ) ≠ 0)]

private theorem pairPowerMean_hasDerivAt_zero (d : ℕ) (q : ℝ) :
    HasDerivAt (twoStepTiltPairPowerMean d q) 0 0 := by
  have hp : HasDerivAt (fun x : ℝ => (1 + x) ^ q) q 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
      (hasDerivAt_id 0)).rpow_const (p := q) (Or.inl (by norm_num))
    convert! h using 1
    simp only [Pi.add_apply, id_eq, zero_add, add_zero, Real.one_rpow, one_mul, mul_one]
  have hm : HasDerivAt (fun x : ℝ => (1 - x) ^ q) (-q) 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (hasDerivAt_id 0)).rpow_const (p := q) (Or.inl (by norm_num))
    convert! h using 1
    simp only [Pi.sub_apply, id_eq, zero_sub, sub_zero, Real.one_rpow, neg_one_mul, mul_one]
  have h := (((hasDerivAt_const (0 : ℝ) (2 * (d : ℝ) - 2)).add hp).add hm).div_const
    (2 * (d : ℝ))
  change HasDerivAt (fun x : ℝ =>
    (2 * (d : ℝ) - 2 + (1 + x) ^ q + (1 - x) ^ q) / (2 * (d : ℝ))) 0 0
  convert! h using 1
  simp only [zero_add, add_neg_cancel, zero_div]

theorem twoStepTiltPairPowerMean_le_exp_quadratic {d : ℕ} (hd : 0 < d) (q : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      twoStepTiltPairPowerMean d q t ≤ Real.exp (B * t ^ 2) := by
  have hp : ContDiffOn ℝ (2 : ℕ) (fun x : ℝ => (1 + x) ^ q)
      (Icc (0 : ℝ) (1 / 2)) :=
    (contDiff_const.add contDiff_id).contDiffOn.rpow_const_of_ne
      (fun x hx => by change 1 + x ≠ 0; linarith only [hx.1])
  have hm : ContDiffOn ℝ (2 : ℕ) (fun x : ℝ => (1 - x) ^ q)
      (Icc (0 : ℝ) (1 / 2)) :=
    (contDiff_const.sub contDiff_id).contDiffOn.rpow_const_of_ne
      (fun x hx => by change 1 - x ≠ 0; linarith only [hx.2])
  have hf : ContDiffOn ℝ (2 : ℕ) (twoStepTiltPairPowerMean d q)
      (Icc (0 : ℝ) (1 / 2)) :=
    ((contDiffOn_const.add hp).add hm).div_const (2 * (d : ℝ))
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) (1 / 2)) 0 :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) 0 ⟨le_rfl, by norm_num⟩
  have hderiv : derivWithin (twoStepTiltPairPowerMean d q) (Icc (0 : ℝ) (1 / 2)) 0 = 0 :=
    (pairPowerMean_hasDerivAt_zero d q).hasDerivWithinAt.derivWithin hu
  have hpoly (t : ℝ) : taylorWithinEval (twoStepTiltPairPowerMean d q) 1
      (Icc (0 : ℝ) (1 / 2)) 0 t = 1 := by
    rw [taylorWithinEval_succ (twoStepTiltPairPowerMean d q) 0
      (Icc (0 : ℝ) (1 / 2)) 0 t,
      taylor_within_zero_eval, iteratedDerivWithin_one, hderiv,
      twoStepTiltPairPowerMean_zero hd q]
    simp only [smul_zero, add_zero]
  obtain ⟨A, hA⟩ := exists_taylor_mean_remainder_bound
    (n := 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) hf
  refine ⟨|A| + 1, by positivity, ?_⟩
  intro t ht
  have hrem := hA t ht
  rw [hpoly, Real.norm_eq_abs, sub_zero] at hrem
  have hupper : twoStepTiltPairPowerMean d q t - 1 ≤ A * t ^ 2 :=
    (le_abs_self _).trans hrem
  have hAB : A ≤ |A| + 1 := by linarith only [le_abs_self A]
  have hbound := mul_le_mul_of_nonneg_right hAB (sq_nonneg t)
  calc
    _ ≤ 1 + (|A| + 1) * t ^ 2 := by linarith only [hupper, hbound]
    _ ≤ _ := by
      rw [add_comm]
      exact Real.add_one_le_exp _

end
end LeanPractice.PathOverlap.Internal
