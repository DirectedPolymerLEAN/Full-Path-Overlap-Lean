module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingPointwise
public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingAverages

/-! The actual constrained fractional-moment recurrence of Birkner--Sun
(2010), printed428--429. The heat-kernel gap is removed pointwise; the remaining
prefix and suffix use disjoint uniform environment increments. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem average_double_sum_factor {σ ι κ : Type*}
    [Fintype σ] [Fintype ι] [Fintype κ]
    (P : σ → ι → ℝ) (Q : σ → κ → ℝ) (B : ι → κ → ℝ) (D : ℝ) :
    (∑ s, ∑ i, P s i * ∑ j, B i j * Q s j) / D =
      ∑ i, ∑ j, B i j * ((∑ s, P s i * Q s j) / D) := by
  have hnum : (∑ s, ∑ i, P s i * ∑ j, B i j * Q s j) =
      ∑ i, ∑ j, B i j * ∑ s, P s i * Q s j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [hnum]
  simp only [Finset.sum_div, mul_div_assoc]

theorem constrained_fractional_moment_recurrence {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 1 < z → z ≤ 2 →
      ∀ (L : ℕ+) (N : ℕ), L.val ≤ N →
        let a : ℕ → ℝ := fun M =>
          (∑ s : WalkSteps d M,
            Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) γ) /
              (2 * (d : ℝ)) ^ M
        a N ≤ ∑ i ∈ Finset.range L.val, a i *
          ∑ j ∈ Finset.range (N - L.val + 1),
            C * Real.rpow ((N - j - i : ℕ) : ℝ) (-((d : ℝ) * γ / 2)) * a j := by
  obtain ⟨C, hC, hpoint⟩ := pointwise_constrained_fractional_bound hd hd3 γ hγ0 hγ1
  refine ⟨C, hC, ?_⟩
  intro z hz hz2 L N hLN
  let a : ℕ → ℝ := fun M =>
    (∑ s : WalkSteps d M,
      Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) γ) /
        (2 * (d : ℝ)) ^ M
  let P : WalkSteps d N → Fin L.val → ℝ := fun s i =>
    Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd hd3 z
      (fun k : Fin i.val => s ⟨k.val, by have hi := i.isLt; omega⟩)) γ
  let Q : WalkSteps d N → Fin (N - L.val + 1) → ℝ := fun s j =>
    Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd hd3 z
      (fun k : Fin j.val => s ⟨(N - j.val) + k.val, by have hj := j.isLt; omega⟩)) γ
  let B : Fin L.val → Fin (N - L.val + 1) → ℝ := fun i j =>
    C * Real.rpow ((N - j.val - i.val : ℕ) : ℝ) (-((d : ℝ) * γ / 2))
  have hflanks (i : Fin L.val) (j : Fin (N - L.val + 1)) :
      (∑ s : WalkSteps d N, P s i * Q s j) / (2 * (d : ℝ)) ^ N = a i.val * a j.val := by
    have hij : i.val + j.val ≤ N := by
      have hi := i.isLt
      have hj := j.isLt
      omega
    exact average_walk_disjoint_flanks hd i.val j.val hij
      (fun u => Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd hd3 z u) γ)
      (fun v => Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd hd3 z v) γ)
  have hfin : a N ≤ ∑ i : Fin L.val, a i.val *
      ∑ j : Fin (N - L.val + 1), B i j * a j.val := by
    calc
      a N ≤ (∑ s : WalkSteps d N,
          ∑ i : Fin L.val, P s i * ∑ j : Fin (N - L.val + 1), B i j * Q s j) /
            (2 * (d : ℝ)) ^ N := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg (by positivity) N)
        apply Finset.sum_le_sum
        intro s _
        exact hpoint z hz hz2 L N hLN s
      _ = ∑ i : Fin L.val, ∑ j : Fin (N - L.val + 1),
          B i j * ((∑ s : WalkSteps d N, P s i * Q s j) / (2 * (d : ℝ)) ^ N) :=
        average_double_sum_factor P Q B _
      _ = ∑ i : Fin L.val, ∑ j : Fin (N - L.val + 1),
          B i j * (a i.val * a j.val) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hflanks]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  change a N ≤ ∑ i ∈ Finset.range L.val, a i *
    ∑ j ∈ Finset.range (N - L.val + 1),
      C * Real.rpow ((N - j - i : ℕ) : ℝ) (-((d : ℝ) * γ / 2)) * a j
  simpa only [B, Finset.sum_range] using hfin

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
