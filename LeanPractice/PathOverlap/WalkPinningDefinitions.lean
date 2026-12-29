module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.CollisionCount
public import LeanPractice.PathOverlap.Frozen.WalkPinning.PartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionGreenFunction
import Drafts.PathOverlap.Frozen.WalkCollisionGreenFunctionSpec
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

/-! Elementary finite-path consequences of the exact approved walk-pinning formulas.
Physical collision times run from 1 through N; no terminal constraint is imposed. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal
public section

@[simp] theorem walkCollisionCount_zero {d : ℕ} (hd : 0 < d) (s t : WalkSteps d 0) :
    walkCollisionCount hd s t = 0 := by
  simp [walkCollisionCount]

theorem walkCollisionCount_symm {d N : ℕ} (hd : 0 < d) (s t : WalkSteps d N) :
    walkCollisionCount hd s t = walkCollisionCount hd t s := by
  unfold walkCollisionCount
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
      walkPositionAt hd t k.val (Finset.mem_Icc.mp k.property).2
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

@[simp] theorem walkCollisionCount_self {d N : ℕ} (hd : 0 < d) (s : WalkSteps d N) :
    walkCollisionCount hd s s = N := by
  simp [walkCollisionCount]

theorem walkCollisionCount_le {d N : ℕ} (hd : 0 < d) (s t : WalkSteps d N) :
    walkCollisionCount hd s t ≤ N := by
  unfold walkCollisionCount
  calc
    _ ≤ ∑ _k : ↥(Finset.Icc (1 : ℕ) N), (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro k _
      split_ifs <;> omega
    _ = N := by simp

theorem walkPinningPartitionFunction_pos {d N : ℕ} (hd : 0 < d)
    (h : ℝ) (s : WalkSteps d N) : 0 < walkPinningPartitionFunction hd h s := by
  let : NeZero d := ⟨hd.ne'⟩
  exact div_pos (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
    (pow_pos (mul_pos (by norm_num) (Nat.cast_pos.2 hd)) N)

@[simp] theorem walkPinningPartitionFunction_zero_horizon {d : ℕ} (hd : 0 < d)
    (h : ℝ) (s : WalkSteps d 0) : walkPinningPartitionFunction hd h s = 1 := by
  simp only [walkPinningPartitionFunction, walkCollisionCount_zero, Nat.cast_zero,
    mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, card_walkSteps, pow_zero, div_one]

@[simp] theorem walkPinningPartitionFunction_zero_reward {d N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) : walkPinningPartitionFunction hd 0 s = 1 := by
  have hden : (2 * (d : ℝ)) ^ N ≠ 0 := pow_ne_zero _ (by positivity)
  simp only [walkPinningPartitionFunction, zero_mul, Real.exp_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, card_walkSteps, div_self hden]

theorem walkPinningPartitionFunction_mono_reward {d N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) {h k : ℝ} (hhk : h ≤ k) :
    walkPinningPartitionFunction hd h s ≤ walkPinningPartitionFunction hd k s := by
  apply div_le_div_of_nonneg_right _ (pow_nonneg (by positivity) _)
  apply Finset.sum_le_sum
  intro t _
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hhk (Nat.cast_nonneg _))

theorem one_le_walkPinningPartitionFunction {d N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) {h : ℝ} (hh : 0 ≤ h) :
    1 ≤ walkPinningPartitionFunction hd h s := by
  simpa only [walkPinningPartitionFunction_zero_reward] using
    walkPinningPartitionFunction_mono_reward hd s hh

theorem walkPinningPartitionFunction_le_exp {d N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) {h : ℝ} (hh : 0 ≤ h) :
    walkPinningPartitionFunction hd h s ≤ Real.exp (h * (N : ℝ)) := by
  have hden : 0 < (2 * (d : ℝ)) ^ N := pow_pos (by positivity) _
  apply (div_le_iff₀ hden).2
  calc
    _ ≤ ∑ _t : WalkSteps d N, Real.exp (h * (N : ℝ)) := by
      apply Finset.sum_le_sum
      intro t _
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (Nat.cast_le.2 (walkCollisionCount_le hd s t)) hh)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_walkSteps, mul_comm]

theorem exp_walkCollisionCount_eq_prod {d N : ℕ} (hd : 0 < d)
    (h : ℝ) (s t : WalkSteps d N) :
    Real.exp (h * (walkCollisionCount hd s t : ℝ)) =
      ∏ k : ↥(Finset.Icc (1 : ℕ) N),
        if walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
            walkPositionAt hd t k.val (Finset.mem_Icc.mp k.property).2
          then Real.exp h else 1 := by
  rw [walkCollisionCount, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro k _
  split_ifs with hk
  · simp only [Nat.cast_one, mul_one]
  · simp only [Nat.cast_zero, mul_zero, Real.exp_zero]


/-- The finite binomial expansion, retaining the empty subset of collision times. -/
theorem exp_walkCollisionCount_eq_sum_subsets {d N : ℕ} (hd : 0 < d)
    (h : ℝ) (s t : WalkSteps d N) :
    Real.exp (h * (walkCollisionCount hd s t : ℝ)) =
      ∑ A ∈ (Finset.univ : Finset ↥(Finset.Icc (1 : ℕ) N)).powerset,
        (Real.exp h - 1) ^ A.card *
          (if ∀ k ∈ A,
            walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
              walkPositionAt hd t k.val (Finset.mem_Icc.mp k.property).2
            then (1 : ℝ) else 0) := by
  rw [exp_walkCollisionCount_eq_prod]
  calc
    _ = ∏ k : ↥(Finset.Icc (1 : ℕ) N),
        (1 + (Real.exp h - 1) *
          (if walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
              walkPositionAt hd t k.val (Finset.mem_Icc.mp k.property).2
            then (1 : ℝ) else 0)) := by
      apply Finset.prod_congr rfl
      intro k _
      split_ifs <;> ring
    _ = _ := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_boole]
      split_ifs <;> rfl

/-- Averaging the finite collision-subset expansion over the second walk. -/
theorem walkPinningPartitionFunction_eq_sum_subsets {d N : ℕ} (hd : 0 < d)
    (h : ℝ) (s : WalkSteps d N) :
    walkPinningPartitionFunction hd h s =
      ∑ A ∈ (Finset.univ : Finset ↥(Finset.Icc (1 : ℕ) N)).powerset,
        (Real.exp h - 1) ^ A.card *
          ((∑ t : WalkSteps d N,
            if ∀ k ∈ A,
              walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
                walkPositionAt hd t k.val (Finset.mem_Icc.mp k.property).2
              then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ N) := by
  unfold walkPinningPartitionFunction
  simp_rw [exp_walkCollisionCount_eq_sum_subsets]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.mul_sum, mul_div_assoc]


/-- Matching a walk with itself supplies a positive collision term at every horizon. -/
theorem walkCollisionProbability_pos {d : ℕ} (hd : 0 < d) (N : ℕ) :
    0 < walkCollisionProbability hd N := by
  let : NeZero d := ⟨hd.ne'⟩
  apply div_pos _ (pow_pos (mul_pos (by norm_num) (Nat.cast_pos.2 hd)) (2 * N))
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro s _
  have hterm : (1 : ℝ) ≤ ∑ t : WalkSteps d N,
      if walkPositionAt hd s N (le_refl N) = walkPositionAt hd t N (le_refl N)
        then (1 : ℝ) else 0 := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset (WalkSteps d N)))
      (f := fun t => if walkPositionAt hd s N (le_refl N) =
          walkPositionAt hd t N (le_refl N) then (1 : ℝ) else 0)
      (fun t _ => by split_ifs <;> norm_num) (Finset.mem_univ s)
    simpa only [ite_eq_left rfl, ite_true] using h
  exact zero_lt_one.trans_le hterm

theorem walkCollisionGreenFunction_pos {d : ℕ} (hd : 0 < d) :
    0 < walkCollisionGreenFunction hd := by
  exact (ENNReal.ofReal_pos.2 (walkCollisionProbability_pos hd 1)).trans_le
    (ENNReal.le_tsum (f := fun j : ℕ+ => ENNReal.ofReal (walkCollisionProbability hd j)) 1)

theorem walkCollisionGreenFunction_toReal_pos {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) :
    0 < (walkCollisionGreenFunction hd).toReal := by
  exact ENNReal.toReal_pos (walkCollisionGreenFunction_pos hd).ne'
    ((LeanPractice.PathOverlap.walkCollisionGreenFunction_spec d hd).2 hd3).ne

theorem walkPinning_critical_reward_pos {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) :
    0 < Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹) := by
  apply Real.log_pos
  exact lt_add_of_pos_right 1 (inv_pos.2 (walkCollisionGreenFunction_toReal_pos hd hd3))

end
end LeanPractice.PathOverlap.Internal
