module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseBlockPenalty
public import Mathlib.Probability.Moments.Variance

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! One-block cost in Lacoin, arXiv:0901.0699v3, equations (4.39)–(4.40).
The weak upper tail bounds the strict event on which the penalty is active. -/

open MeasureTheory ProbabilityTheory
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem coarseBlockPenalty_original_cost : (
∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → ℝ) (_hL2 : MemLp U 2 P)
    (_hmean : (∫ z, U z ∂P) = 0) (_hvar : variance U P ≤ 1)
    (K t : ℝ) (_hK : 0 ≤ K) (_ht : 0 ≤ t),
  let cost := fun z => Real.exp (-t * coarseBlockPenalty K (U z))
  P.real {z | Real.exp (K ^ 2) ≤ U z} ≤ Real.exp (-2 * K ^ 2) ∧
    Integrable cost P ∧
    (∫ z, cost z ∂P) ≤ 1 + Real.exp (-2 * K ^ 2 + t * K) ∧
    (t ≤ 2 * K → (∫ z, cost z ∂P) ≤ 2)
) := by
  intro Ω _ P _ U hU hmean hvar K t hK ht cost
  let a := Real.exp (K ^ 2)
  have ha : 0 < a := Real.exp_pos _
  have htail : P.real {z | a ≤ U z} ≤ Real.exp (-2 * K ^ 2) := by
    have hsub : {z | a ≤ U z} ⊆ {z | a ≤ |U z - ∫ w, U w ∂P|} := by
      intro z hz
      change a ≤ |U z - ∫ w, U w ∂P|
      rw [hmean, sub_zero]
      exact le_trans hz (le_abs_self _)
    calc
      _ ≤ variance U P / a ^ 2 :=
        ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg U P) (sq_nonneg _))
          ((measure_mono hsub).trans (meas_ge_le_variance_div_sq hU ha))
      _ ≤ 1 / a ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ = _ := by
        dsimp only [a]
        rw [one_div, neg_mul, Real.exp_neg, two_mul, Real.exp_add, sq (Real.exp _)]
  let A := {z | a < U z}
  have hA : NullMeasurableSet A P := nullMeasurableSet_lt aemeasurable_const hU.aemeasurable
  let c := Real.exp (t * K) - 1
  have hcost : cost = fun z => 1 + A.indicator (fun _ => c) z := by
    funext z
    change Real.exp (-t * (if a < U z then -K else 0)) = _
    by_cases hz : a < U z
    · rw [ite_eq_left hz, Set.indicator_of_mem (show z ∈ A from hz), neg_mul_neg]
      exact (add_sub_cancel _ _).symm
    · rw [ite_eq_right hz, Set.indicator_of_notMem (show z ∉ A from hz), mul_zero,
        Real.exp_zero, add_zero]
  have hi : Integrable (A.indicator (fun _ => c)) P := (integrable_const c).indicator₀ hA
  have hi1 : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const _
  have hprob : P.real A ≤ Real.exp (-2 * K ^ 2) :=
    (measureReal_mono (show A ⊆ {z | a ≤ U z} from fun z hz => (show a < U z from hz).le)).trans htail
  have hb : (∫ z, cost z ∂P) ≤ 1 + Real.exp (-2 * K ^ 2 + t * K) := by
    rw [hcost, integral_add hi1 hi, integral_indicator₀ hA, setIntegral_const,
        smul_eq_mul, integral_const, probReal_univ, one_smul, Real.exp_add]
    exact add_le_add_right (mul_le_mul hprob (sub_le_self _ zero_le_one)
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht hK))) (Real.exp_pos _).le) _
  refine ⟨htail, hcost.symm ▸ hi1.add hi, hb, fun h => hb.trans ?_⟩
  have he : -2 * K ^ 2 + t * K ≤ 0 := by
    calc
      _ ≤ -2 * K ^ 2 + (2 * K) * K := add_le_add_right (mul_le_mul_of_nonneg_right h hK) _
      _ = 0 := by ring
  exact (add_le_add_right (Real.exp_le_one_iff.mpr he) _).trans (by norm_num)

end
end LeanPractice.PathOverlap.Internal
