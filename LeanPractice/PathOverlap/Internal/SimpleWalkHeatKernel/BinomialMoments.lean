module

public import LeanPractice.PathOverlap.Internal.RandomWalkBinomialBounds
public import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

/-! Finite binomial estimates used to bound coordinate-product mixtures. -/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

theorem sum_binomialWeight (q : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), binomialWeight q k m) = 1 := by
  calc
    _ = ∑ k ∈ Finset.range (m + 1),
        q ^ k * (1 - q) ^ (m - k) * (m.choose k : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      unfold binomialWeight
      ring
    _ = (q + (1 - q)) ^ m := (add_pow q (1 - q) m).symm
    _ = 1 := by rw [show q + (1 - q) = 1 by ring, one_pow]

theorem choose_mul_ascFactorial (m k r : ℕ) :
    (m + 1).ascFactorial r * m.choose k =
      (m + r).choose (k + r) * (k + 1).ascFactorial r := by
  induction r with
  | zero => simp only [Nat.ascFactorial_zero, Nat.add_zero, one_mul, mul_one]
  | succ r ih =>
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
    calc
      _ = (m + r + 1) * ((m + 1).ascFactorial r * m.choose k) := by ring
      _ = (m + r + 1) * ((m + r).choose (k + r) * (k + 1).ascFactorial r) := by rw [ih]
      _ = ((m + r + 1) * (m + r).choose (k + r)) * (k + 1).ascFactorial r := by ring
      _ = ((m + r + 1).choose (k + r + 1) * (k + r + 1)) *
          (k + 1).ascFactorial r := by rw [Nat.add_one_mul_choose_eq]
      _ = _ := by
        rw [show m + (r + 1) = m + r + 1 by omega,
          show k + (r + 1) = k + r + 1 by omega]
        ring

theorem binomialWeight_shift_ascFactorial (q : ℝ) (hq : 0 < q) (k m r : ℕ) :
    ((m + 1).ascFactorial r : ℝ) *
      (binomialWeight q k m / ((k + 1).ascFactorial r : ℝ)) =
        binomialWeight q (k + r) (m + r) / q ^ r := by
  have hc : ((m + 1).ascFactorial r : ℝ) * (m.choose k : ℝ) =
      ((m + r).choose (k + r) : ℝ) * ((k + 1).ascFactorial r : ℝ) := by
    exact_mod_cast choose_mul_ascFactorial m k r
  have hfac : ((k + 1).ascFactorial r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ascFactorial_pos k r).ne'
  unfold binomialWeight
  rw [pow_add, Nat.add_sub_add_right]
  field_simp [hq.ne', hfac]
  linear_combination hc * (1 - q) ^ (m - k)

theorem sum_binomialWeight_div_ascFactorial_le (q : ℝ) (hq0 : 0 < q)
    (hq1 : q ≤ 1) (m r : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      binomialWeight q k m / ((k + 1).ascFactorial r : ℝ)) ≤
        (1 / q ^ r) / ((m + 1).ascFactorial r : ℝ) := by
  have hs : (∑ k ∈ Finset.range (m + 1), binomialWeight q (k + r) (m + r)) ≤ 1 := by
    rw [← sum_binomialWeight q (m + r)]
    apply Finset.sum_le_sum_of_injOn (fun k : ℕ => k + r)
    · intro a _ b _ he
      exact Nat.add_right_cancel he
    · intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      simp only [Finset.mem_range] at hk ⊢
      omega
    · intro k _
      exact le_rfl
    · intro k _ _
      exact binomialWeight_nonneg q hq0.le hq1 _ _
  have he : ((m + 1).ascFactorial r : ℝ) *
      (∑ k ∈ Finset.range (m + 1),
        binomialWeight q k m / ((k + 1).ascFactorial r : ℝ)) =
        (∑ k ∈ Finset.range (m + 1), binomialWeight q (k + r) (m + r)) / q ^ r := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun k _ => binomialWeight_shift_ascFactorial q hq0 k m r)
  have hb := div_le_div_of_nonneg_right hs (pow_nonneg hq0.le r)
  rw [← he] at hb
  apply (le_div_iff₀ (by exact_mod_cast Nat.ascFactorial_pos m r :
    0 < ((m + 1).ascFactorial r : ℝ))).mpr
  simpa only [mul_comm] using hb

theorem central_binomial_power_mul_ascFactorial_le (k m r : ℕ) (hkm : k ≤ m) :
    normalizedCentralBinomial (k / 2) ^ r * ((k + 1).ascFactorial r : ℝ) ≤
      (2 * ((r : ℝ) + 1)) ^ r * Real.sqrt ((m : ℝ) + 1) ^ r := by
  let a := normalizedCentralBinomial (k / 2)
  let s : ℝ := (k / 2 : ℕ) + 1
  have ha : 0 ≤ a := normalizedCentralBinomial_nonneg _
  have hs : 0 < s := by dsimp only [s]; positivity
  have hs1 : 1 ≤ s := by
    dsimp only [s]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hsq : a ^ 2 * s ≤ 1 :=
    (le_div_iff₀ hs).mp (normalizedCentralBinomial_sq_le (k / 2))
  have has : a * s ≤ Real.sqrt s := by
    apply Real.le_sqrt_of_sq_le
    have hmul := mul_le_mul_of_nonneg_right hsq hs.le
    nlinarith only [hmul]
  have hk : (k : ℝ) ≤ 2 * s := by
    dsimp only [s]
    exact_mod_cast (show k ≤ 2 * (k / 2 + 1) by omega)
  have hr : (r : ℝ) ≤ (r : ℝ) * s := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  have hkr : (k : ℝ) + r ≤ (2 * ((r : ℝ) + 1)) * s := by
    nlinarith only [hk, hr, mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) hs.le]
  have hsm : s ≤ (m : ℝ) + 1 := by
    dsimp only [s]
    exact_mod_cast (show k / 2 + 1 ≤ m + 1 by omega)
  have hfac : ((k + 1).ascFactorial r : ℝ) ≤ ((k : ℝ) + r) ^ r := by
    exact_mod_cast Nat.ascFactorial_le_pow_add k r
  have hbase : a * ((k : ℝ) + r) ≤ (2 * ((r : ℝ) + 1)) * Real.sqrt ((m : ℝ) + 1) := by
    calc
      _ ≤ a * ((2 * ((r : ℝ) + 1)) * s) := mul_le_mul_of_nonneg_left hkr ha
      _ = (2 * ((r : ℝ) + 1)) * (a * s) := by ring
      _ ≤ (2 * ((r : ℝ) + 1)) * Real.sqrt s :=
        mul_le_mul_of_nonneg_left has (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsm) (by positivity)
  calc
    _ ≤ a ^ r * (((k : ℝ) + r) ^ r) :=
      mul_le_mul_of_nonneg_left hfac (pow_nonneg ha r)
    _ = (a * ((k : ℝ) + r)) ^ r := (mul_pow _ _ _).symm
    _ ≤ ((2 * ((r : ℝ) + 1)) * Real.sqrt ((m : ℝ) + 1)) ^ r :=
      pow_le_pow_left₀ (mul_nonneg ha (by positivity)) hbase r
    _ = _ := mul_pow _ _ _

theorem sqrt_pow_div_pow_eq_rpow (x : ℝ) (hx : 0 < x) (r : ℕ) :
    Real.sqrt x ^ r / x ^ r = Real.rpow x (-(r : ℝ) / 2) := by
  change Real.sqrt x ^ r / x ^ r = x ^ (-(r : ℝ) / 2)
  have hnum : Real.sqrt x ^ r = x ^ ((r : ℝ) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt _ hx.le, Real.rpow_natCast]
  rw [hnum, ← Real.rpow_natCast x r, ← Real.rpow_sub hx]
  congr 1
  ring

theorem sum_binomialWeight_central_power_le (q : ℝ) (hq0 : 0 < q)
    (hq1 : q ≤ 1) (m r : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      binomialWeight q k m * normalizedCentralBinomial (k / 2) ^ r) ≤
        ((2 * ((r : ℝ) + 1)) ^ r / q ^ r) *
          Real.rpow ((m : ℝ) + 1) (-(r : ℝ) / 2) := by
  have hfac : ((m : ℝ) + 1) ^ r ≤ ((m + 1).ascFactorial r : ℝ) := by
    exact_mod_cast Nat.pow_succ_le_ascFactorial (m + 1) r
  calc
    _ ≤ ∑ k ∈ Finset.range (m + 1), binomialWeight q k m *
        (((2 * ((r : ℝ) + 1)) ^ r * Real.sqrt ((m : ℝ) + 1) ^ r) /
          ((k + 1).ascFactorial r : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
      apply mul_le_mul_of_nonneg_left _ (binomialWeight_nonneg q hq0.le hq1 k m)
      exact (le_div_iff₀ (by exact_mod_cast Nat.ascFactorial_pos k r :
        0 < ((k + 1).ascFactorial r : ℝ))).mpr
          (central_binomial_power_mul_ascFactorial_le k m r hkm)
    _ = ((2 * ((r : ℝ) + 1)) ^ r * Real.sqrt ((m : ℝ) + 1) ^ r) *
        (∑ k ∈ Finset.range (m + 1),
          binomialWeight q k m / ((k + 1).ascFactorial r : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ ((2 * ((r : ℝ) + 1)) ^ r * Real.sqrt ((m : ℝ) + 1) ^ r) *
        ((1 / q ^ r) / ((m + 1).ascFactorial r : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_binomialWeight_div_ascFactorial_le q hq0 hq1 m r)
        (by positivity)
    _ = ((2 * ((r : ℝ) + 1)) ^ r / q ^ r) *
        (Real.sqrt ((m : ℝ) + 1) ^ r / ((m + 1).ascFactorial r : ℝ)) := by ring
    _ ≤ ((2 * ((r : ℝ) + 1)) ^ r / q ^ r) *
        (Real.sqrt ((m : ℝ) + 1) ^ r / ((m : ℝ) + 1) ^ r) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    _ = _ := by rw [sqrt_pow_div_pow_eq_rpow _ (by positivity)]

end
end LeanPractice.PathOverlap.Internal
