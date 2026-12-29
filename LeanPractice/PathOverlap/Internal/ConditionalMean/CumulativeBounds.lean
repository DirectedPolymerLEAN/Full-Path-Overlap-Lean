module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.CumulativeScalars
public import Mathlib.Data.PNat.Basic
import LeanPractice.PathOverlap.Internal.DefectiveConvolution
import Mathlib.Tactic

/-!
# Cumulative renewal bounds from finite convolution

The actual unit convolution and tail estimates are explicit local inputs to
this ordinary lemma. Their producers are required in each actual-law application.
The unknown renewal sequence is never assumed summable.
-/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- Square-root tail bounds and a unit convolution give both cumulative bounds.
The endpoint is the number of terms, so the sum is over `0,...,N-1`. -/
theorem cumulative_bounds_of_unit_convolution (u R : ℕ → ℝ)
    (hu : ∀ n, 0 ≤ u n) (hRanti : Antitone R)
    (hconv : ∀ n, (∑ i ∈ Finset.range (n + 1), u i * R (n - i)) = 1)
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ n : ℕ, c / Real.sqrt ((n : ℝ) + 1) ≤ R n)
    (hupper : ∀ n : ℕ, R n ≤ C / Real.sqrt ((n : ℝ) + 1)) (N : ℕ+) :
    Real.sqrt (N : ℝ) / (2 * C) ≤ ∑ i ∈ Finset.range (N : ℕ), u i ∧
      (∑ i ∈ Finset.range (N : ℕ), u i) ≤ Real.sqrt (N : ℝ) / c := by
  let U : ℝ := ∑ i ∈ Finset.range (N : ℕ), u i
  let V : ℝ := ∑ i ∈ Finset.range (N : ℕ), R i
  have hU : 0 ≤ U := Finset.sum_nonneg (fun i _ => hu i)
  have hR (n : ℕ) : 0 ≤ R n :=
    (div_nonneg hc.le (Real.sqrt_nonneg _)).trans (hlower n)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr N.pos
  have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN
  have hV : V ≤ (2 * C) * Real.sqrt (N : ℝ) := by
    calc
      V ≤ ∑ i ∈ Finset.range (N : ℕ), C * (Real.sqrt ((i : ℝ) + 1))⁻¹ :=
        Finset.sum_le_sum (fun i _ => by simpa only [div_eq_mul_inv] using hupper i)
      _ = C * ∑ i ∈ Finset.range (N : ℕ), (Real.sqrt ((i : ℝ) + 1))⁻¹ :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ C * (2 * Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_succ_le (N : ℕ)) hC.le
      _ = _ := by ring
  have hNUV : (N : ℝ) ≤ U * V := by
    have h := sum_range_convolution_le R u hR hu (N : ℕ)
    simpa only [hconv, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      using h
  constructor
  · apply (div_le_iff₀ (mul_pos (by norm_num) hC)).mpr
    have hprod : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) ≤
        (U * (2 * C)) * Real.sqrt (N : ℝ) := by
      calc
        _ = (N : ℝ) := by rw [← pow_two, Real.sq_sqrt hN.le]
        _ ≤ U * V := hNUV
        _ ≤ U * ((2 * C) * Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_left hV hU
        _ = _ := by ring
    exact (mul_le_mul_iff_of_pos_right hsqrt).mp hprod
  · have hlast : ((N : ℕ) - 1) + 1 = (N : ℕ) := by
      have := N.pos
      omega
    have hlastR : (((N : ℕ) - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast hlast
    have hlast_lower : c / Real.sqrt (N : ℝ) ≤ R ((N : ℕ) - 1) := by
      simpa only [hlastR] using hlower ((N : ℕ) - 1)
    have hunit : R ((N : ℕ) - 1) * U ≤ 1 := by
      calc
        _ = ∑ i ∈ Finset.range (N : ℕ), u i * R ((N : ℕ) - 1) := by
          dsimp only [U]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ ≤ ∑ i ∈ Finset.range (N : ℕ), u i * R ((N : ℕ) - 1 - i) :=
          Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_left (hRanti (Nat.sub_le _ _)) (hu i))
        _ = 1 := by simpa only [hlast] using hconv ((N : ℕ) - 1)
    have hr : (c * U) / Real.sqrt (N : ℝ) ≤ 1 := by
      calc
        _ = (c / Real.sqrt (N : ℝ)) * U := by ring
        _ ≤ R ((N : ℕ) - 1) * U := mul_le_mul_of_nonneg_right hlast_lower hU
        _ ≤ 1 := hunit
    apply (le_div_iff₀ hc).mpr
    have hm : c * U ≤ Real.sqrt (N : ℝ) := by
      simpa only [one_mul] using (div_le_iff₀ hsqrt).mp hr
    simpa only [mul_comm] using hm

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
