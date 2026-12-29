module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseSpaceTimeBlock
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarsePairCoefficient
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import LeanPractice.PathOverlap.Frozen.LowTemperature.FiniteEnvironmentTiltDensity
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.Tilted

import Drafts.PathOverlap.Frozen.CoarsePairCoefficientBlockBounds
import LeanPractice.PathOverlap.Internal.LowTemperature.ActualTiltedQuadratic
import LeanPractice.PathOverlap.Internal.LowTemperature.NearZeroTiltedLp
import LeanPractice.PathOverlap.Internal.LowTemperature.FiniteQuadraticMoments
import LeanPractice.PathOverlap.Internal.LowTemperature.BlockPairSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tilted mean and variance for the ordered block statistic of Lacoin,
arXiv:0901.0699v3, (4.35), (4.42), (4.51) and (4.55)–(4.60). -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
universe u
namespace LeanPractice.PathOverlap.Internal
open LowTemperature
public section

theorem exists_near_zero_coarse_block_quadratic_tilted_moments : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (_hmean : (∫ x : ℝ, x ∂ν) = 0) (_hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ => Real.exp (b * |x|)) ν),
  ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, 0 ≤ β → β < ε →
    ∃ hExp : Integrable (fun x : ℝ => Real.exp (β * x)) ν,
    let ρ := ν.tilted (fun x : ℝ => β * x)
    let m := ∫ x : ℝ, x ∂ρ
    MemLp (fun x : ℝ => x) 2 ρ ∧
    ∀ (n k : ℕ+) (hn : 1 < n.val) (a : LatticeSite 2) (r : ℕ)
        (C₆ C₇ : ℝ) (h₆ : 1 ≤ C₆) (h₇ : 1 ≤ C₇)
        (_hr : (r : ℝ) ≤ C₆ * Real.sqrt (n.val : ℝ)),
      let B := coarseSpaceTimeBlock n k a r
      let V := fun p q : ↥B => coarsePairCoefficient n hn C₆ C₇
        (zero_lt_one.trans_le h₆) (zero_lt_one.trans_le h₇) p.val q.val
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ↥B → Ω → ℝ) (_hi : iIndepFun X P)
          (_hLaw : ∀ p, IdentDistrib (X p) id P ν)
          (T : Finset ↥B) (_hT : Set.InjOn (fun p : ↥B => p.val.1) (T : Set ↥B)),
        let Q := P.withDensity (fun z => ENNReal.ofReal
          (finiteEnvironmentTiltDensity ν β hExp T (fun p => X p z)))
        let U := fun z => ∑ p : ↥B, ∑ q : ↥B, V p q * X p z * X q z
        let S := ∑ p ∈ T, ∑ q ∈ T, V p q
        IsProbabilityMeasure Q ∧ MemLp U 2 Q ∧ Integrable U Q ∧
          (∫ z, U z ∂Q) = m ^ 2 * S ∧
          β ^ 2 / 4 * S ≤ (∫ z, U z ∂Q) ∧
          variance U Q ≤ 1 + 32 * β ^ 2 ∧ 1 + 32 * β ^ 2 ≤ 10
) := by
  intro ν _ hmean hsecond hexp
  obtain ⟨s, hs, hquad⟩ :=
    exists_near_zero_actual_tilted_quadratic_bounds.{0, u} ν hmean hsecond hexp
  obtain ⟨t, ht, hscalar⟩ := exists_near_zero_tilted_L2_moments ν hmean hsecond hexp
  refine ⟨min (min s t) (1 / 2), lt_min (lt_min hs ht) (by norm_num), fun β hβ hε => ?_⟩
  obtain ⟨hsmall, hhalf⟩ := lt_min_iff.mp hε
  obtain ⟨hExp, hfamily⟩ := hquad β hβ (hsmall.trans_le (min_le_left s t))
  have hLp := (hscalar β hβ (hsmall.trans_le (min_le_right s t))).2.2.1
  have hten : 1 + 32 * β ^ 2 ≤ 10 := by
    linarith only [pow_le_pow_left₀ hβ hhalf.le 2]
  refine ⟨hExp, hLp, ?_⟩
  intro n k hn a r C₆ C₇ h₆ h₇ hr B V Ω _ P _ X hi hLaw T hT Q U S
  have hp := zero_lt_one.trans_le h₆
  have hq := zero_lt_one.trans_le h₇
  have hV (p q : ↥B) : 0 ≤ V p q := pair_nonneg n hn C₆ C₇ hp hq p.val q.val
  have hdiag (p : ↥B) : V p p = 0 :=
    pair_eq_zero_of_time_eq n hn C₆ C₇ hp hq p.val p.val rfl
  have hsym (p q : ↥B) : V p q = V q p := pair_symmetric n hn C₆ C₇ hp hq p.val q.val
  obtain ⟨hQ, hU2, hUint, hmeanU, hlower, _, _, hvar⟩ :=
    hfamily ↥B Ω P X hi hLaw V hV hdiag hsym T
  have hU : finiteQuadraticForm V X = U := funext (finiteQuadraticForm_eq_double_sum V X)
  rw [← hU]
  refine ⟨hQ, hU2, hUint, hmeanU, hlower, hvar.trans ?_, hten⟩
  obtain ⟨hcoeff, hselected⟩ :=
    coarse_pair_coefficient_block_bounds n k hn a r C₆ C₇ h₆ h₇ hr
  have hrows := (hselected T hT).2.2
  exact add_le_add
    ((mul_le_mul_of_nonneg_left hcoeff (by norm_num : (0 : ℝ) ≤ 8)).trans (by norm_num))
    (mul_le_of_le_one_right (mul_nonneg (by norm_num) (sq_nonneg β)) hrows)

end
end LeanPractice.PathOverlap.Internal
