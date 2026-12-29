module

public import LeanPractice.PathOverlap.Internal.FiniteExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-! Differentiation of a finite exponential sum and its integrable expectation. -/

open MeasureTheory Filter Set
open scoped BigOperators Classical Topology

namespace LeanPractice.PathOverlap.Internal
@[expose] public section

noncomputable def finiteAffineLogSumExp {ι : Type*} [Fintype ι]
    (A B : ι → ℝ) (c t : ℝ) : ℝ :=
  Real.log ((∑ i, Real.exp (A i + t * B i)) / c)

noncomputable def finiteAffineSlope {ι : Type*} [Fintype ι]
    (A B : ι → ℝ) (t : ℝ) : ℝ :=
  (∑ i, B i * Real.exp (A i + t * B i)) / (∑ i, Real.exp (A i + t * B i))

theorem finite_affine_exp_sum_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (A B : ι → ℝ) (t : ℝ) : 0 < ∑ i, Real.exp (A i + t * B i) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem hasDerivAt_finiteAffineLogSumExp {ι : Type*} [Fintype ι] [Nonempty ι]
    (A B : ι → ℝ) (c : ℝ) (hc : 0 < c) (t : ℝ) :
    HasDerivAt (finiteAffineLogSumExp A B c) (finiteAffineSlope A B t) t := by
  have hS : HasDerivAt (fun r => ∑ i, Real.exp (A i + r * B i))
      (∑ i, B i * Real.exp (A i + t * B i)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [mul_comm] using
      ((hasDerivAt_mul_const (x := t) (B i)).const_add (A i)).exp
  have hpos := div_pos (finite_affine_exp_sum_pos A B t) hc
  have h := (hS.div_const c).log hpos.ne'
  change HasDerivAt (fun r => finiteAffineLogSumExp A B c r) (finiteAffineSlope A B t) t
  simpa only [finiteAffineLogSumExp, finiteAffineSlope, div_div_div_cancel_right₀ hc.ne'] using h

theorem norm_finiteAffineSlope_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (A B : ι → ℝ) (t : ℝ) : ‖finiteAffineSlope A B t‖ ≤ ∑ i, |B i| := by
  let K := ∑ i, |B i|
  have hpos := finite_affine_exp_sum_pos A B t
  rw [finiteAffineSlope, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).2
  change |∑ i, B i * Real.exp (A i + t * B i)| ≤ K * ∑ i, Real.exp (A i + t * B i)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => abs_nonneg (B i)) (Finset.mem_univ i))
    (Real.exp_nonneg _)

theorem hasDerivAt_integral_finiteAffineLogSumExp {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [Fintype ι] [Nonempty ι]
    (A B : ι → Ω → ℝ) (hmA : ∀ i, Measurable (A i)) (hmB : ∀ i, Measurable (B i))
    (hiA : ∀ i, Integrable (A i) P) (hiB : ∀ i, Integrable (B i) P)
    (c : ℝ) (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun r => ∫ z, finiteAffineLogSumExp (fun i => A i z) (fun i => B i z) c r ∂P)
      (∫ z, finiteAffineSlope (fun i => A i z) (fun i => B i z) t ∂P) t := by
  have hW (r : ℝ) (i : ι) : Measurable (fun z => Real.exp (A i z + r * B i z)) :=
    ((hmA i).add ((hmB i).const_mul r)).exp
  have hF (r : ℝ) : Measurable
      (fun z => finiteAffineLogSumExp (fun i => A i z) (fun i => B i z) c r) :=
    ((Finset.measurable_sum _ fun i _ => hW r i).div_const _).log
  have hG : Measurable (fun z => finiteAffineSlope (fun i => A i z) (fun i => B i z) t) :=
    (Finset.measurable_sum _ fun i _ => (hmB i).mul (hW t i)).div
      (Finset.measurable_sum _ fun i _ => hW t i)
  have hInt : Integrable
      (fun z => finiteAffineLogSumExp (fun i => A i z) (fun i => B i z) c t) P := by
    have h := (integrable_log_sum_exp (fun i => (hiA i).add ((hiB i).const_mul t))).sub
      (integrable_const (Real.log c))
    refine h.congr (Eventually.of_forall fun z => ?_)
    exact (Real.log_div (finite_affine_exp_sum_pos (fun i => A i z) (fun i => B i z) t).ne' hc.ne').symm
  have hBound : Integrable (fun z => ∑ i, |B i z|) P :=
    integrable_finsetSum _ fun i _ => (hiB i).abs
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    (F := fun r z => finiteAffineLogSumExp (fun i => A i z) (fun i => B i z) c r)
    (F' := fun r z => finiteAffineSlope (fun i => A i z) (fun i => B i z) r)
    univ_mem (Eventually.of_forall fun r => (hF r).aestronglyMeasurable) hInt hG.aestronglyMeasurable
    (Eventually.of_forall fun z r _ => norm_finiteAffineSlope_le (fun i => A i z) (fun i => B i z) r)
    hBound (Eventually.of_forall fun z r _ =>
      hasDerivAt_finiteAffineLogSumExp (fun i => A i z) (fun i => B i z) c hc r)).2

end
end LeanPractice.PathOverlap.Internal
