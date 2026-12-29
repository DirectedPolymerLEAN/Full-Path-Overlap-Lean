module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite fractional gap moments from the approved power-tail assumption.
This alternative derivation comes from the full-path overlap calculations
on renewal counts. It uses Mathlib by import. No Mathlib source is copied
or changed. -/

open scoped BigOperators ENNReal
open Filter MeasureTheory

namespace LeanPractice.PathOverlap.Internal.RenewalDecay
public section

theorem gap_square_weight_bound (K : PMF ℕ+) (p b : ℝ)
    (hp : 2 ≤ p) (hb : 0 < b)
    (hK : Tendsto
      (fun n : ℕ+ => (K n).toReal * Real.rpow (n : ℝ) p)
      atTop (nhds b)) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ+, (K n).toReal * (n : ℝ) ^ 2 ≤ A := by
  have he : ∀ᶠ n : ℕ+ in atTop,
      (K n).toReal * Real.rpow (n : ℝ) p < b + 1 :=
    hK.eventually (gt_mem_nhds (lt_add_one b))
  obtain ⟨m, hm⟩ := eventually_atTop.1 he
  let A : ℝ := max (b + 1) ((m : ℝ) ^ 2)
  refine ⟨A, lt_of_lt_of_le (by linarith only [hb]) (le_max_left _ _), ?_⟩
  intro n
  by_cases hmn : m ≤ n
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt n.pos
    have hpow : (n : ℝ) ^ 2 ≤ Real.rpow (n : ℝ) p := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hp
    exact (mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg).trans
      ((hm n hmn).le.trans (le_max_left _ _))
  · have hnm : (n : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (not_le.mp hmn).le
    have hmass : (K n).toReal ≤ (1 : ℝ) := by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (K.coe_le_one n)
    calc
      (K n).toReal * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hmass
      _ ≤ (m : ℝ) ^ 2 := by
        simpa only [pow_two] using mul_self_le_mul_self (Nat.cast_nonneg n.val) hnm
      _ ≤ A := le_max_right _ _

theorem summable_gap_fractional_moment (K : PMF ℕ+) (p b q : ℝ)
    (hp : 2 ≤ p) (hb : 0 < b)
    (hK : Tendsto
      (fun n : ℕ+ => (K n).toReal * Real.rpow (n : ℝ) p)
      atTop (nhds b)) (hq : q < 1) :
    Summable (fun n : ℕ+ => (K n).toReal * Real.rpow (n : ℝ) q) := by
  obtain ⟨A, _, hA⟩ := gap_square_weight_bound K p b hp hb hK
  have hsN : Summable (fun n : ℕ => Real.rpow (n : ℝ) (q - 2)) :=
    Real.summable_nat_rpow.mpr (by linarith only [hq])
  have hs : Summable (fun n : ℕ+ => A * Real.rpow (n : ℝ) (q - 2)) :=
    (hsN.comp_injective PNat.coe_injective).mul_left A
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun n => ?_) hs
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have heq : (n : ℝ) ^ 2 * Real.rpow (n : ℝ) (q - 2) = Real.rpow (n : ℝ) q := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_two, ← Real.rpow_add hn]
    congr 1
    ring
  calc
    (K n).toReal * Real.rpow (n : ℝ) q =
        ((K n).toReal * (n : ℝ) ^ 2) * Real.rpow (n : ℝ) (q - 2) := by
      rw [mul_assoc, heq]
    _ ≤ A * Real.rpow (n : ℝ) (q - 2) :=
      mul_le_mul_of_nonneg_right (hA n) (Real.rpow_nonneg hn.le _)

theorem integrable_gap_fractional_power (K : PMF ℕ+) (p b q : ℝ)
    (hp : 2 ≤ p) (hb : 0 < b)
    (hK : Tendsto
      (fun n : ℕ+ => (K n).toReal * Real.rpow (n : ℝ) p)
      atTop (nhds b)) (hq : q < 1) :
    letI : MeasurableSpace ℕ+ := ⊤
    Integrable (fun n : ℕ+ => Real.rpow (n : ℝ) q) K.toMeasure := by
  let : MeasurableSpace ℕ+ := ⊤
  have hs := summable_gap_fractional_moment K p b q hp hb hK hq
  rw [← Measure.sum_smul_dirac K.toMeasure]
  apply integrable_sum_dirac
  · intro n
    rw [K.toMeasure_apply_singleton n (measurableSet_singleton n)]
    exact K.apply_ne_top n
  · apply hs.congr
    intro n
    rw [K.toMeasure_apply_singleton n (measurableSet_singleton n)]
    simp only [Real.rpow_eq_pow, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n.val) q)]

end
end LeanPractice.PathOverlap.Internal.RenewalDecay
