module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

@[expose] noncomputable def normalizedCentralBinomial (n : ℕ) : ℝ :=
  (Nat.centralBinom n : ℝ) / 4 ^ n

theorem normalizedCentralBinomial_zero : normalizedCentralBinomial 0 = 1 := by
  norm_num [normalizedCentralBinomial, Nat.centralBinom]

theorem normalizedCentralBinomial_nonneg (n : ℕ) : 0 ≤ normalizedCentralBinomial n := by
  exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)

theorem normalizedCentralBinomial_succ (n : ℕ) :
    normalizedCentralBinomial (n + 1) =
      normalizedCentralBinomial n * ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) := by
  have h : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold normalizedCentralBinomial
  rw [pow_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hp : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  nlinarith only [h]

theorem normalizedCentralBinomial_sq_le (n : ℕ) :
    normalizedCentralBinomial n ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num [normalizedCentralBinomial_zero]
  | succ n ih =>
    rw [normalizedCentralBinomial_succ, mul_pow]
    calc
      _ ≤ (1 / ((n : ℝ) + 1)) *
          ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 :=
        mul_le_mul_of_nonneg_right ih (sq_nonneg _)
      _ ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have h1 : 0 < (n : ℝ) + 1 := by positivity
        have h2 : 0 < (n : ℝ) + 1 + 1 := by positivity
        field_simp
        nlinarith only [hn]

theorem normalizedCentralBinomial_cube_le (n : ℕ) :
    normalizedCentralBinomial n ^ 3 ≤ 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  have h := Real.rpow_le_rpow (sq_nonneg (normalizedCentralBinomial n))
    (normalizedCentralBinomial_sq_le n) (by norm_num : 0 ≤ (3 / 2 : ℝ))
  have hl : (normalizedCentralBinomial n ^ 2) ^ (3 / 2 : ℝ) =
      normalizedCentralBinomial n ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (normalizedCentralBinomial_nonneg n)]
    norm_num
  rw [hl, Real.div_rpow (by norm_num : 0 ≤ (1 : ℝ)) hn, Real.one_rpow] at h
  exact h

theorem summable_normalizedCentralBinomial_cube :
    Summable (fun n : ℕ => normalizedCentralBinomial n ^ 3) := by
  have h : Summable (fun n : ℕ => 1 / |(n : ℝ) + 1| ^ (3 / 2 : ℝ)) :=
    (Real.summable_one_div_nat_add_rpow 1 (3 / 2)).2 (by norm_num)
  have h' : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
    exact h.congr fun n => by rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  exact h'.of_nonneg_of_le (fun n => pow_nonneg (normalizedCentralBinomial_nonneg n) _) normalizedCentralBinomial_cube_le

@[expose] noncomputable def binomialWeight (q : ℝ) (k m : ℕ) : ℝ :=
  (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k)

theorem hasSum_binomialWeight (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    HasSum (fun m : ℕ => binomialWeight q k m) (1 / q) := by
  have hr : ‖1 - q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hq1)]
    linarith
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one (r := 1 - q) k hr).mul_left (q ^ k)
  have hv : q ^ k * (1 / (1 - (1 - q)) ^ (k + 1)) = 1 / q := by
    rw [sub_sub_cancel, pow_succ]
    have hq : q ≠ 0 := hq0.ne'
    have hqk : q ^ k ≠ 0 := pow_ne_zero k hq
    field_simp
  rw [hv] at hs
  have hs' : HasSum (fun n : ℕ => binomialWeight q k (n + k)) (1 / q) := by
    convert hs using 1
    ext n
    simp only [binomialWeight, Nat.add_sub_cancel_right]
    ring
  have hz : ∑ i ∈ Finset.range k, binomialWeight q k i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [binomialWeight, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi),
      Nat.cast_zero, zero_mul]
  have h := (hasSum_nat_add_iff k).mp hs'
  simpa only [hz, add_zero] using h

theorem binomialWeight_nonneg (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k m : ℕ) :
    0 ≤ binomialWeight q k m :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
    (pow_nonneg (sub_nonneg.mpr hq1) _)

theorem summable_binomial_mixture (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (B : ℕ → ℝ) (hB0 : ∀ k, 0 ≤ B k) (hB : Summable B) :
    Summable (fun m : ℕ => ∑ k ∈ Finset.range (m + 1), binomialWeight q k m * B k) := by
  let F : ℕ × ℕ → ℝ := fun p => binomialWeight q p.1 p.2 * B p.1
  have hF (p : ℕ × ℕ) : 0 ≤ F p :=
    mul_nonneg (binomialWeight_nonneg q hq0.le hq1.le _ _) (hB0 _)
  have hs (k : ℕ) : HasSum (fun m => F (k, m)) ((1 / q) * B k) :=
    (hasSum_binomialWeight q hq0 hq1 k).mul_right (B k)
  have hcols : Summable (fun k => ∑' m, F (k, m)) := by
    have heq (k : ℕ) : (∑' m, F (k, m)) = (1 / q) * B k := (hs k).tsum_eq
    simpa only [heq] using hB.mul_left (1 / q)
  have hprod : Summable F :=
    (summable_prod_of_nonneg hF).mpr ⟨fun k => (hs k).summable, hcols⟩
  have hswap : Summable (fun p : ℕ × ℕ => F (p.2, p.1)) :=
    hprod.comp_injective (Equiv.prodComm ℕ ℕ).injective
  have hrows : Summable (fun m => ∑' k, F (k, m)) :=
    ((summable_prod_of_nonneg (fun p : ℕ × ℕ => hF (p.2, p.1))).mp hswap).2
  apply hrows.congr
  intro m
  apply tsum_eq_sum
  intro k hk
  have hmk : m < k := by
    have hk' : m + 1 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
    omega
  simp only [F, binomialWeight, Nat.choose_eq_zero_of_lt hmk, Nat.cast_zero, zero_mul]

theorem summable_repeated_normalizedCentralBinomial_cube :
    Summable (fun n : ℕ => normalizedCentralBinomial (n / 2) ^ 3) := by
  have he (n : ℕ) : (2 * n) / 2 = n := by omega
  have ho (n : ℕ) : (2 * n + 1) / 2 = n := by omega
  apply Summable.even_add_odd
  · simpa only [he] using summable_normalizedCentralBinomial_cube
  · simpa only [ho] using summable_normalizedCentralBinomial_cube

end
end LeanPractice.PathOverlap.Internal
