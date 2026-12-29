module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingWalk
import LeanPractice.PathOverlap.Internal.SimpleWalkHeatKernelUpper
import LeanPractice.PathOverlap.Internal.RenewalDecay.PartialSums

/-! Remove the middle transition pointwise before averaging the disorder.
The fixed-dimensional constant is chosen before z, both horizons and every path. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem double_fractional_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : ι → ℝ) (Q : κ → ℝ) (W : ι → κ → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ j, 0 ≤ Q j) (hW : ∀ i j, 0 ≤ W i j)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑ i, P i * ∑ j, W i j * Q j) ^ γ ≤
      ∑ i, (P i) ^ γ * ∑ j, (W i j) ^ γ * (Q j) ^ γ := by
  have hinner (i : ι) : 0 ≤ ∑ j, W i j * Q j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hW i j) (hQ j))
  calc
    _ ≤ ∑ i, (P i * ∑ j, W i j * Q j) ^ γ :=
      RenewalDecay.finite_rpow_sum_le Finset.univ _ γ hγ0 hγ1
        (fun i _ => mul_nonneg (hP i) (hinner i))
    _ = ∑ i, (P i) ^ γ * (∑ j, W i j * Q j) ^ γ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.mul_rpow (hP i) (hinner i)]
    _ ≤ ∑ i, (P i) ^ γ * ∑ j, (W i j * Q j) ^ γ := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hP i) γ)
      exact RenewalDecay.finite_rpow_sum_le Finset.univ _ γ hγ0 hγ1
        (fun j _ => mul_nonneg (hW i j) (hQ j))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg (fun x : ℝ => (P i) ^ γ * x)
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.mul_rpow (hW i j) (hQ j)]

theorem renewal_edge_rpow_upper {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 1 < z → z ≤ 2 →
      ∀ n : ℕ, 0 < n → ∀ x : LatticeSite d,
        Real.rpow ((z / (walkCollisionGreenFunction hd).toReal) *
          simpleWalkTransitionProbability hd n x) γ ≤
        C * Real.rpow (n : ℝ) (-((d : ℝ) * γ / 2)) := by
  obtain ⟨C0, hC0, hkernel⟩ := simple_walk_transition_probability_rpow_upper hd hγ.le
  have hG := walkCollisionGreenFunction_toReal_pos hd hd3
  let R : ℝ := (2 / (walkCollisionGreenFunction hd).toReal) ^ γ
  refine ⟨R * C0, mul_pos (Real.rpow_pos_of_pos (div_pos zero_lt_two hG) γ) hC0, ?_⟩
  intro z hz hz2 n hn x
  simp only [Real.rpow_eq_pow] at hkernel ⊢
  have hz0 : 0 ≤ z := zero_le_one.trans hz.le
  have hcoef : 0 ≤ z / (walkCollisionGreenFunction hd).toReal := div_nonneg hz0 hG.le
  have hcoefle : z / (walkCollisionGreenFunction hd).toReal ≤
      2 / (walkCollisionGreenFunction hd).toReal :=
    div_le_div_of_nonneg_right hz2 hG.le
  have hprob := simpleWalkTransitionProbability_nonneg hd n x
  have hpowcoef := Real.rpow_le_rpow hcoef hcoefle hγ.le
  have hpowprob := hkernel n hn x
  calc
    _ = (z / (walkCollisionGreenFunction hd).toReal) ^ γ *
        (simpleWalkTransitionProbability hd n x) ^ γ := Real.mul_rpow hcoef hprob
    _ ≤ R * (C0 * (n : ℝ) ^ (-(d : ℝ) * γ / 2)) :=
      mul_le_mul hpowcoef hpowprob (Real.rpow_nonneg hprob γ)
        (Real.rpow_nonneg (div_nonneg zero_le_two hG.le) γ)
    _ = (R * C0) * (n : ℝ) ^ (-((d : ℝ) * γ / 2)) := by
      rw [show -(d : ℝ) * γ / 2 = -((d : ℝ) * γ / 2) by ring]
      ring

theorem pointwise_constrained_fractional_bound {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 1 < z → z ≤ 2 →
      ∀ (L : ℕ+) (N : ℕ) (hLN : L.val ≤ N) (s : WalkSteps d N),
        Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) γ ≤
          ∑ i : Fin L.val,
            Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd hd3 z
              (fun k : Fin i.val => s ⟨k.val, by have hi := i.isLt; omega⟩)) γ *
            ∑ j : Fin (N - L.val + 1),
              C * Real.rpow ((N - j.val - i.val : ℕ) : ℝ) (-((d : ℝ) * γ / 2)) *
                Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd hd3 z
                  (fun k : Fin j.val => s ⟨(N - j.val) + k.val, by
                    have hj := j.isLt
                    omega⟩)) γ := by
  obtain ⟨C, hC, hedge⟩ := renewal_edge_rpow_upper hd hd3 γ hγ0
  refine ⟨C, hC, ?_⟩
  intro z hz hz2 L N hLN s
  simp only [Real.rpow_eq_pow] at hedge ⊢
  have hz0 : 0 ≤ z := zero_le_one.trans hz.le
  let x : ℕ → LatticeSite d := fun t c => ∑ r : Fin N,
    if r.val < t ∧ (s r).1 = c then (if (s r).2 then (1 : ℤ) else -1) else 0
  let w : ℕ → ℕ → ℝ := fun a b => (z / (walkCollisionGreenFunction hd).toReal) *
    simpleWalkTransitionProbability hd (b - a) (x b - x a)
  have hw (a b : ℕ) (hab : a < b) (hbN : b ≤ N) :
      w a b = (z / (walkCollisionGreenFunction hd).toReal) *
        simpleWalkTransitionProbability hd (b - a)
          (walkPositionAt hd s b hbN - walkPositionAt hd s a (hab.le.trans hbN)) := rfl
  let P : Fin L.val → ℝ := fun i =>
    walkPinningRenewalConstrainedPartitionFunction hd hd3 z
      (fun k : Fin i.val => s ⟨k.val, by have hi := i.isLt; omega⟩)
  let Q : Fin (N - L.val + 1) → ℝ := fun j =>
    walkPinningRenewalConstrainedPartitionFunction hd hd3 z
      (fun k : Fin j.val => s ⟨(N - j.val) + k.val, by have hj := j.isLt; omega⟩)
  have hP (i : Fin L.val) : 0 ≤ P i :=
    walkPinningRenewalConstrainedPartitionFunction_nonneg hd hd3 hz0 _
  have hQ (j : Fin (N - L.val + 1)) : 0 ≤ Q j :=
    walkPinningRenewalConstrainedPartitionFunction_nonneg hd hd3 hz0 _
  have hW (i : Fin L.val) (j : Fin (N - L.val + 1)) : 0 ≤ w i.val (N - j.val) :=
    mul_nonneg (div_nonneg hz0 ENNReal.toReal_nonneg)
      (simpleWalkTransitionProbability_nonneg hd _ _)
  have hsum : walkPinningRenewalConstrainedPartitionFunction hd hd3 z s =
      ∑ i : Fin L.val, P i * ∑ j : Fin (N - L.val + 1), w i.val (N - j.val) * Q j :=
    renewal_constrained_straddling hd hd3 z s w hw L hLN
  have hmoment := double_fractional_sum_le P Q (fun i j => w i.val (N - j.val))
    hP hQ hW γ hγ0 hγ1.le
  rw [← hsum] at hmoment
  change (walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) ^ γ ≤
    ∑ i : Fin L.val, (P i) ^ γ * ∑ j : Fin (N - L.val + 1),
      C * ((N - j.val - i.val : ℕ) : ℝ) ^ (-((d : ℝ) * γ / 2)) * (Q j) ^ γ
  refine hmoment.trans ?_
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hP i) γ)
  apply Finset.sum_le_sum
  intro j _
  have hgap : 0 < N - j.val - i.val := by
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hbound := hedge z hz hz2 (N - j.val - i.val) hgap (x (N - j.val) - x i.val)
  exact mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg (hQ j) γ)

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
