module

public import Drafts.PathOverlap.Frozen.OriginalBlockPenaltyCost
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar choices for the one-block application of the geometric moment criterion.
The exponent is one half. The cost uses the original disorder, and the scale
choice uses no additional moment of the tilted field.
-/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem choose_penalty_level (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ δ / 3 + Real.exp (-K) + 10 * Real.exp (-2 * K ^ 2) ≤ δ := by
  let K := max 1 (Real.log (33 / δ))
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K, hK, ?_⟩
  have h : 33 / δ ≤ Real.exp K := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    exact le_max_right _ _
  have hsmall : Real.exp (-K) ≤ δ / 33 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    nlinarith only [(div_le_iff₀ hδ).mp h]
  have hsmaller : Real.exp (-2 * K ^ 2) ≤ Real.exp (-K) :=
    Real.exp_le_exp.mpr (by nlinarith only [hK, sq_nonneg (K - 1)])
  linarith only [hδ, hsmall, hsmaller]

theorem choose_square_block (β K C₆ C₇ : ℝ) (hβ : 0 < β) (h₆ : 0 < C₆) (h₇ : 0 < C₇) :
    ∃ l : ℕ+, 1 < (l ^ 2 : ℕ+).val ∧
      2 * Real.exp (K ^ 2) ≤ β ^ 2 * Real.sqrt (Real.log ((l ^ 2 : ℕ+).val : ℝ)) /
        (800 * C₆ * C₇) := by
  let t := 2 * Real.exp (K ^ 2) * (800 * C₆ * C₇) / β ^ 2
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (t ^ 2))
  have h1 : (1 : ℝ) < m := (Real.one_le_exp (sq_nonneg t)).trans_lt hm
  have hm1 : 1 < m := by exact_mod_cast h1
  let l : ℕ+ := ⟨m, Nat.zero_lt_of_lt hm1⟩
  have hm2 : (l ^ 2 : ℕ+).val = m ^ 2 := by rfl
  refine ⟨l, ?_, ?_⟩
  · rw [hm2]
    exact one_lt_pow₀ hm1 (by decide)
  rw [hm2, Nat.cast_pow]
  have hlog : t ^ 2 ≤ Real.log ((m : ℝ) ^ 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact hm.le.trans (by nlinarith only [h1, sq_nonneg ((m : ℝ) - 1)])
  have hs : t ≤ Real.sqrt (Real.log ((m : ℝ) ^ 2)) :=
    (le_abs_self t).trans ((Real.sqrt_sq_eq_abs t) ▸ Real.sqrt_le_sqrt hlog)
  rw [le_div_iff₀ (by positivity), mul_comm (β ^ 2)]
  exact (div_le_iff₀ (by positivity : 0 < β ^ 2)).mp hs

theorem inverse_penalty_cost {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → ℝ) (hL2 : MemLp U 2 P)
    (hmean : (∫ z, U z ∂P) = 0) (hvar : variance U P ≤ 1) (K : ℝ) (hK : 1 ≤ K) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (coarseBlockPenalty K (U z))) ^
      (-(1 / 2 : ℝ) / (1 - 1 / 2)) ∂P) ≤ ENNReal.ofReal 2 := by
  obtain ⟨_, hi, _, h⟩ := LeanPractice.PathOverlap.coarseBlockPenalty_original_cost Ω P U
    hL2 hmean hvar K 1 (by linarith) zero_le_one
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (h (by linarith)))
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => (Real.exp_pos _).le)]
  apply le_of_eq
  apply lintegral_congr
  intro z
  rw [show -(1 / 2 : ℝ) / (1 - 1 / 2) = -1 by norm_num, ENNReal.rpow_neg_one,
    neg_one_mul, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]

end
end LeanPractice.PathOverlap.Internal
