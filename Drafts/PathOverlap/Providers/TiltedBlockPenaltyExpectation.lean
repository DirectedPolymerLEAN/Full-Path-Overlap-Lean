module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseBlockPenalty
public import Mathlib.Probability.Moments.Variance

import Mathlib.Tactic.Linarith

/-! Chebyshev estimate for the tilted law in Lacoin, arXiv:0901.0699v3,
(4.60)–(4.62). Equality at the threshold leaves the weight equal to one. -/

open MeasureTheory ProbabilityTheory
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem coarseBlockPenalty_tilted_expectation : (
∀ (Ω : Type u) [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (U : Ω → ℝ) (_hL2 : MemLp U 2 Q) (_hvar : variance U Q ≤ 10)
    (K : ℝ) (_hK : 0 ≤ K),
  let weight := fun z => Real.exp (coarseBlockPenalty K (U z))
  Integrable weight Q ∧ (∫ z, weight z ∂Q) ≤ 1 ∧
    (2 * Real.exp (K ^ 2) ≤ (∫ z, U z ∂Q) →
      Q.real {z | U z ≤ Real.exp (K ^ 2)} ≤ 10 * Real.exp (-2 * K ^ 2) ∧
      (∫ z, weight z ∂Q) ≤ Real.exp (-K) + 10 * Real.exp (-2 * K ^ 2))
) := by
  intro Ω _ Q _ U hL2 hvar K hK weight
  let A := {z | U z ≤ Real.exp (K ^ 2)}
  have hA : NullMeasurableSet A Q := nullMeasurableSet_le hL2.aemeasurable aemeasurable_const
  have hconst : Integrable (fun _ : Ω => Real.exp (-K)) Q := integrable_const _
  have hind : Integrable (A.indicator (fun _ : Ω => 1 - Real.exp (-K))) Q :=
    (integrable_const _).indicator₀ hA
  have hw : weight = fun z => Real.exp (-K) + A.indicator (fun _ => 1 - Real.exp (-K)) z := by
    funext z
    dsimp only [weight, coarseBlockPenalty]
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz, ite_eq_right (not_lt.mpr hz), Real.exp_zero, add_sub_cancel]
    · rw [Set.indicator_of_notMem hz, ite_eq_left (lt_of_not_ge hz), add_zero]
  have hvalue : (∫ z, weight z ∂Q) = Real.exp (-K) + Q.real A * (1 - Real.exp (-K)) := by
    rw [hw, integral_add hconst hind, integral_const, probReal_univ, one_smul,
      integral_indicator₀ hA, setIntegral_const, smul_eq_mul]
  refine ⟨?_, ?_, fun hmean => ?_⟩
  · rw [hw]
    exact hconst.add hind
  · rw [hvalue]
    have hsub := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hK))
    exact (add_le_add_right (mul_le_of_le_one_left hsub measureReal_le_one) _).trans_eq
      (add_sub_cancel _ _)
  · have hsubset : A ⊆ {z | Real.exp (K ^ 2) ≤ |U z - (∫ y, U y ∂Q)|} := by
      intro z hz
      change U z ≤ Real.exp (K ^ 2) at hz
      change Real.exp (K ^ 2) ≤ |U z - (∫ y, U y ∂Q)|
      exact le_trans (by linarith only [hmean, hz]) (neg_le_abs _)
    have htail : Q.real A ≤ 10 * Real.exp (-2 * K ^ 2) := by
      calc
        Q.real A ≤ variance U Q / Real.exp (K ^ 2) ^ 2 :=
          ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg U Q) (sq_nonneg _))
            ((measure_mono hsubset).trans (meas_ge_le_variance_div_sq hL2 (Real.exp_pos _)))
        _ ≤ 10 / Real.exp (K ^ 2) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
        _ = 10 * Real.exp (-2 * K ^ 2) := by
          rw [div_eq_mul_inv, neg_mul, Real.exp_neg, two_mul, Real.exp_add, sq (Real.exp _)]
    refine ⟨htail, ?_⟩
    rw [hvalue]
    exact add_le_add_right ((mul_le_of_le_one_right measureReal_nonneg
      (sub_le_self _ (Real.exp_pos _).le)).trans htail) _

end
end LeanPractice.PathOverlap.Internal
