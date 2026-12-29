module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.KernelTail
import Mathlib.Tactic

/-! The nonnegative mass bound for the finite-window recurrence kernel. -/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

/-- Cutting a shifted power tail below a positive window endpoint preserves
summability and gives a bound in terms of the remaining distance. -/
theorem cutoff_power_tail_bound (p : ℝ) (hp : 1 < p) (L : ℕ+) (i : ℕ)
    (hi : i < (L : ℕ)) :
    let f : ℕ → ℝ := fun k =>
      if (L : ℕ) ≤ k then Real.rpow ((k - i : ℕ) : ℝ) (-p) else 0
    Summable f ∧ (∑' k, f k) ≤
      (1 + (p - 1)⁻¹) * Real.rpow (((L : ℕ) - i : ℕ) : ℝ) (1 - p) := by
  let f : ℕ → ℝ := fun k =>
    if (L : ℕ) ≤ k then Real.rpow ((k - i : ℕ) : ℝ) (-p) else 0
  let s : ℕ+ := ⟨(L : ℕ) - i, Nat.sub_pos_of_lt hi⟩
  obtain ⟨hshift, hbound⟩ := shifted_power_tail_bound p hp s
  have hf (n : ℕ) : f (n + (L : ℕ)) =
      Real.rpow ((n + (s : ℕ) : ℕ) : ℝ) (-p) := by
    dsimp only [f, s]
    rw [ite_eq_left (by omega : (L : ℕ) ≤ n + (L : ℕ)),
      Nat.add_sub_assoc hi.le]
    simp only [PNat.mk_coe]
  have hfs : Summable f :=
    (summable_nat_add_iff (L : ℕ)).mp (hshift.congr (fun n => (hf n).symm))
  refine ⟨hfs, ?_⟩
  have hzero : (∑ k ∈ Finset.range (L : ℕ), f k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    dsimp only [f]
    exact ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hk))
  have heq := hfs.sum_add_tsum_nat_add (L : ℕ)
  rw [hzero, zero_add] at heq
  calc
    (∑' k, f k) = ∑' n, f (n + (L : ℕ)) := heq.symm
    _ = ∑' n : ℕ, Real.rpow ((n + (s : ℕ) : ℕ) : ℝ) (-p) := tsum_congr hf
    _ ≤ _ := hbound

/-- The finite-window kernel has a summable nonnegative mass controlled by the
finite expression appearing in the fractional-moment criterion. -/
theorem window_kernel_summable_and_mass (a : ℕ → ℝ) (L : ℕ+)
    (p C : ℝ) (hp : 1 < p) (hC : 0 ≤ C) (ha : ∀ n, 0 ≤ a n) :
    let q : ℕ → ℝ := fun k => if (L : ℕ) ≤ k then
      C * ∑ i ∈ Finset.range (L : ℕ),
        a i * Real.rpow ((k - i : ℕ) : ℝ) (-p) else 0
    Summable q ∧ (∀ k, 0 ≤ q k) ∧
      (∑' k, q k) ≤ C * (1 + (p - 1)⁻¹) *
        ∑ i ∈ Finset.range (L : ℕ),
          a i * Real.rpow (((L : ℕ) - i : ℕ) : ℝ) (1 - p) := by
  let f : ℕ → ℕ → ℝ := fun i k =>
    if (L : ℕ) ≤ k then Real.rpow ((k - i : ℕ) : ℝ) (-p) else 0
  let q : ℕ → ℝ := fun k => if (L : ℕ) ≤ k then
    C * ∑ i ∈ Finset.range (L : ℕ),
      a i * Real.rpow ((k - i : ℕ) : ℝ) (-p) else 0
  have hfi (i : ℕ) (hi : i ∈ Finset.range (L : ℕ)) :
      Summable (f i) ∧ (∑' k, f i k) ≤
        (1 + (p - 1)⁻¹) * Real.rpow (((L : ℕ) - i : ℕ) : ℝ) (1 - p) :=
    cutoff_power_tail_bound p hp L i (Finset.mem_range.mp hi)
  have hqeq (k : ℕ) : q k =
      ∑ i ∈ Finset.range (L : ℕ), (C * a i) * f i k := by
    by_cases hk : (L : ℕ) ≤ k
    · dsimp only [q, f]
      simp only [ite_eq_left hk]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact (mul_assoc C (a i) _).symm
    · dsimp only [q, f]
      simp only [ite_eq_right hk, mul_zero, Finset.sum_const_zero]
  have hsum : HasSum
      (fun k => ∑ i ∈ Finset.range (L : ℕ), (C * a i) * f i k)
      (∑ i ∈ Finset.range (L : ℕ), (C * a i) * (∑' k, f i k)) :=
    hasSum_sum (fun i hi => ((hfi i hi).1.hasSum).mul_left (C * a i))
  have hqs : Summable q := hsum.summable.congr (fun k => (hqeq k).symm)
  refine ⟨hqs, ?_, ?_⟩
  · intro k
    change 0 ≤ q k
    rw [hqeq k]
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (mul_nonneg hC (ha i))
    dsimp only [f]
    exact ite_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) le_rfl
  · calc
      (∑' k, q k) =
          ∑ i ∈ Finset.range (L : ℕ), (C * a i) * (∑' k, f i k) := by
        rw [tsum_congr hqeq]
        exact hsum.tsum_eq
      _ ≤ ∑ i ∈ Finset.range (L : ℕ), (C * a i) *
          ((1 + (p - 1)⁻¹) * Real.rpow (((L : ℕ) - i : ℕ) : ℝ) (1 - p)) :=
        Finset.sum_le_sum (fun i hi =>
          mul_le_mul_of_nonneg_left (hfi i hi).2 (mul_nonneg hC (ha i)))
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
