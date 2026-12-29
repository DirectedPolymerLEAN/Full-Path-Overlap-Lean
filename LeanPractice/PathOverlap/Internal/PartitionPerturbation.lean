module

public import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds for logarithms under changes to finitely many physical-time energies. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal

public section

theorem log_partitionFunction_sub_le {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η ζ : ℕ+ × LatticeSite d → ℝ) (δ : ℝ)
    (h : ∀ s : WalkSteps d N,
      (∑ k : ↥(Finset.Icc (1 : ℕ) N), η
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)) -
      (∑ k : ↥(Finset.Icc (1 : ℕ) N), ζ
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)) ≤ δ) :
    Real.log (partitionFunction hd β η N) - Real.log (partitionFunction hd β ζ N) ≤
      (β : ℝ) * δ := by
  have hw (s : WalkSteps d N) : polymerPathWeight hd β η s ≤
      Real.exp ((β : ℝ) * δ) * polymerPathWeight hd β ζ s := by
    change Real.exp _ ≤ Real.exp _ * Real.exp _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left (h s) β.coe_nonneg
    linarith only [hmul]
  have hZ : partitionFunction hd β η N ≤
      Real.exp ((β : ℝ) * δ) * partitionFunction hd β ζ N := by
    change (∑ s : WalkSteps d N, polymerPathWeight hd β η s) / (2 * (d : ℝ)) ^ N ≤ _
    calc
      _ ≤ (∑ s : WalkSteps d N, Real.exp ((β : ℝ) * δ) * polymerPathWeight hd β ζ s) /
          (2 * (d : ℝ)) ^ N :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => hw s) (by positivity)
      _ = _ := by rw [← Finset.mul_sum, mul_div_assoc]; rfl
  have hlog : Real.log (partitionFunction hd β η N) ≤
      (β : ℝ) * δ + Real.log (partitionFunction hd β ζ N) := by
    apply (Real.log_le_iff_le_exp (partitionFunction_pos hd β η N)).2
    rwa [Real.exp_add, Real.exp_log (partitionFunction_pos hd β ζ N)]
  linarith only [hlog]

theorem abs_log_partitionFunction_sub_le {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η ζ : ℕ+ × LatticeSite d → ℝ) (δ : ℝ)
    (h : ∀ s : WalkSteps d N,
      |(∑ k : ↥(Finset.Icc (1 : ℕ) N), η
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)) -
      (∑ k : ↥(Finset.Icc (1 : ℕ) N), ζ
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))| ≤ δ) :
    |Real.log (partitionFunction hd β η N) - Real.log (partitionFunction hd β ζ N)| ≤
      (β : ℝ) * δ := by
  apply abs_le.mpr
  constructor
  · have hrev := log_partitionFunction_sub_le hd β ζ η δ fun s => by
      have hleft := (abs_le.mp (h s)).1
      linarith only [hleft]
    linarith only [hrev]
  · exact log_partitionFunction_sub_le hd β η ζ δ fun s => (abs_le.mp (h s)).2

theorem abs_log_partitionFunction_le_of_bounded {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (T : ℝ) (hT : ∀ j, |η j| ≤ T) :
    |Real.log (partitionFunction hd β η N)| ≤ (β : ℝ) * (N : ℝ) * T := by
  have hzero : partitionFunction hd β (fun _ => 0) N = 1 := by
    change (∑ _ : WalkSteps d N, Real.exp ((β : ℝ) * ∑ _ : ↥(Finset.Icc (1 : ℕ) N), 0)) /
      (2 * (d : ℝ)) ^ N = 1
    simp only [Finset.sum_const_zero, mul_zero, Real.exp_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, card_walkSteps]
    exact div_self (by positivity)
  have hpath (s : WalkSteps d N) :
      |(∑ k : ↥(Finset.Icc (1 : ℕ) N), η
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)) -
        (∑ _ : ↥(Finset.Icc (1 : ℕ) N), (0 : ℝ))| ≤ (N : ℝ) * T := by
    rw [Finset.sum_const_zero, sub_zero]
    calc
      _ ≤ ∑ k : ↥(Finset.Icc (1 : ℕ) N), |η
          ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
            (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
            walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ↥(Finset.Icc (1 : ℕ) N), T := Finset.sum_le_sum fun _ _ => hT _
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul]
  have h := abs_log_partitionFunction_sub_le hd β η (fun _ => 0) ((N : ℝ) * T) hpath
  rw [hzero, Real.log_one, sub_zero] at h
  simpa only [mul_assoc] using h

theorem abs_log_partitionFunction_sub_le_of_one_time {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η ζ : ℕ+ × LatticeSite d → ℝ) (t : ℕ+) (ht : t.val ≤ N) (D : ℝ)
    (hoff : ∀ j, j.1 ≠ t → η j = ζ j)
    (hat : ∀ x, |η (t, x) - ζ (t, x)| ≤ D) :
    |Real.log (partitionFunction hd β η N) - Real.log (partitionFunction hd β ζ N)| ≤
      (β : ℝ) * D := by
  apply abs_log_partitionFunction_sub_le hd β η ζ D
  intro s
  let j (k : ↥(Finset.Icc (1 : ℕ) N)) : ℕ+ × LatticeSite d :=
    ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
      walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)
  let k₀ : ↥(Finset.Icc (1 : ℕ) N) :=
    ⟨t.val, Finset.mem_Icc.mpr ⟨t.property, ht⟩⟩
  change |(∑ k, η (j k)) - ∑ k, ζ (j k)| ≤ D
  rw [← Finset.sum_sub_distrib]
  have hsum : (∑ k, (η (j k) - ζ (j k))) = η (j k₀) - ζ (j k₀) := by
    apply Finset.sum_eq_single k₀
    · intro k _ hne
      apply sub_eq_zero.mpr
      apply hoff
      intro htime
      apply hne
      apply Subtype.ext
      exact congrArg (fun r : ℕ+ => r.val) htime
    · exact fun h => False.elim (h (Finset.mem_univ k₀))
  rw [hsum]
  exact hat (j k₀).2

end
end LeanPractice.PathOverlap.Internal
