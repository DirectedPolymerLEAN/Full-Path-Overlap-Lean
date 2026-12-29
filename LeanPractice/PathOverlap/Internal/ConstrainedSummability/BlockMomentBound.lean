module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.BlockScalars
public import LeanPractice.PathOverlap.WalkPinningChangeWeight
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalBlockProbability

/-! Compose the actual finite Hölder estimate with two explicit producer bounds.
The suppression bound and renewal-spacing bound are local premises here; their
actual producers must be supplied when assembling the manuscript theorem. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem coarse_moment_bound_of_changed_average
    (γ η C1 C2 : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hη : 0 ≤ η) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (m L : ℕ+) (K : ℝ) (I : Finset ℕ+)
    (hI : ∀ k ∈ I, k.val * L.val ≤ m.val * L.val)
    (hchanged :
      (∑ s : WalkSteps 3 (m.val * L.val),
        walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s I hI *
          walkPinningCoarsePartitionFunction (by decide : 0 < 3) (by decide : 3 ≤ 3)
            (1 + 1 / (L.val : ℝ)) L s I) / (6 : ℝ) ^ (m.val * L.val) ≤
        η ^ I.card * walkPinningRenewalBlockProbability (by decide : 0 < 3)
          (by decide : 3 ≤ 3) (m.val * L.val) L I)
    (hspacing : walkPinningRenewalBlockProbability (by decide : 0 < 3)
        (by decide : 3 ≤ 3) (m.val * L.val) L I ≤
      C1 * C2 ^ I.card * ∏ j ∈ I,
        (((j.val - (I.filter (fun i => i < j)).sup (fun i => i.val) : ℕ) : ℝ)) ^
          (-(7 / 5 : ℝ))) :
    (∑ s : WalkSteps 3 (m.val * L.val),
      (walkPinningCoarsePartitionFunction (by decide : 0 < 3) (by decide : 3 ≤ 3)
        (1 + 1 / (L.val : ℝ)) L s I) ^ γ) / (6 : ℝ) ^ (m.val * L.val) ≤
      C1 ^ γ * ∏ j ∈ I,
        (2 * (η * C2) ^ γ) *
          (((j.val - (I.filter (fun i => i < j)).sup (fun i => i.val) : ℕ) : ℝ)) ^
            (-(7 / 5 : ℝ) * γ) := by
  let z : ℝ := 1 + 1 / (L.val : ℝ)
  let P : ℝ := walkPinningRenewalBlockProbability (by decide : 0 < 3)
    (by decide : 3 ≤ 3) (m.val * L.val) L I
  let A : ℝ := (∑ s : WalkSteps 3 (m.val * L.val),
    walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s I hI *
      walkPinningCoarsePartitionFunction (by decide : 0 < 3) (by decide : 3 ≤ 3) z L s I) /
        (6 : ℝ) ^ (m.val * L.val)
  let w (j : ℕ+) : ℝ :=
    (((j.val - (I.filter (fun i => i < j)).sup (fun i => i.val) : ℕ) : ℝ)) ^ (-(7 / 5 : ℝ))
  have hz : 0 ≤ z := by dsimp only [z]; positivity
  have hA : 0 ≤ A := by
    apply div_nonneg _ (pow_nonneg (by norm_num) _)
    apply Finset.sum_nonneg
    intro s _
    exact mul_nonneg (walkPinningChangeWeight_pos (by decide : 0 < 3) L K γ hγ hγ1 s I hI).le
      (walkPinningCoarsePartitionFunction_nonneg (by decide : 0 < 3) (by decide : 3 ≤ 3) hz L s I)
  have hw (j : ℕ+) : 0 ≤ w j := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbound : A ≤ C1 * (η * C2) ^ I.card * ∏ j ∈ I, w j := by
    calc
      A ≤ η ^ I.card * P := hchanged
      _ ≤ η ^ I.card * (C1 * C2 ^ I.card * ∏ j ∈ I, w j) :=
        mul_le_mul_of_nonneg_left hspacing (pow_nonneg hη _)
      _ = _ := by rw [mul_pow]; ring
  have hh := average_coarse_fractional_moment_le_changed_average
    (by decide : 0 < 3) (by decide : 3 ≤ 3) hz hγ hγ1 L K I hI
  have hh' : (∑ s : WalkSteps 3 (m.val * L.val),
      (walkPinningCoarsePartitionFunction (by decide : 0 < 3) (by decide : 3 ≤ 3) z L s I) ^ γ) /
        (6 : ℝ) ^ (m.val * L.val) ≤ (2 : ℝ) ^ I.card * A ^ γ := by
    simpa only [A, Nat.cast_ofNat, show 2 * (3 : ℝ) = 6 by norm_num] using hh
  calc
    _ ≤ (2 : ℝ) ^ I.card * A ^ γ := hh'
    _ ≤ (2 : ℝ) ^ I.card * (C1 * (η * C2) ^ I.card * ∏ j ∈ I, w j) ^ γ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA hbound hγ.le) (pow_nonneg (by norm_num) _)
    _ = C1 ^ γ * ∏ j ∈ I, (2 * (η * C2) ^ γ * (w j) ^ γ) :=
      block_product_rpow_identity I C1 (η * C2) γ hC1 (mul_nonneg hη hC2) w (fun j _ => hw j)
    _ = _ := by
      apply congrArg (fun x : ℝ => C1 ^ γ * x)
      apply Finset.prod_congr rfl
      intro j _
      dsimp only [w]
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
