module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.PNat.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Integer-scale reward removal within a single physical block. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

/-- One block contains at most L rewards, uniformly before all endpoints. -/
theorem integer_scale_reward_bounds (L : ℕ+) :
    1 < 1 + 1 / (L : ℝ) ∧ 1 + 1 / (L : ℝ) ≤ 2 ∧
      ∀ n : ℕ, n ≤ L.val → (1 + 1 / (L : ℝ)) ^ n ≤ Real.exp 1 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr L.pos
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr L.pos
  have hrecip : 0 < 1 / (L : ℝ) := by positivity
  refine ⟨by linarith only [hrecip], ?_, ?_⟩
  · have hle : 1 / (L : ℝ) ≤ 1 := (div_le_one hL).mpr hL1
    linarith only [hle]
  · intro n hn
    have hz : 0 ≤ 1 + 1 / (L : ℝ) := by positivity
    calc
      _ ≤ (1 + 1 / (L : ℝ)) ^ L.val :=
        pow_le_pow_right₀ (by linarith only [hrecip]) hn
      _ ≤ (Real.exp (1 / (L : ℝ))) ^ L.val := by
        apply pow_le_pow_left₀ hz
        exact (add_comm 1 (1 / (L : ℝ))).le.trans (Real.add_one_le_exp _)
      _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

/-- Removing the reward is pointwise and therefore precedes any expectation. -/
theorem finite_block_reward_removal {ι : Type*} (A : Finset ι) (L : ℕ+)
    (hA : A.card ≤ L.val) (v : ι → ℝ) (hv : ∀ k ∈ A, 0 ≤ v k) :
    (∏ k ∈ A, (1 + 1 / (L : ℝ)) * v k) ≤ Real.exp 1 * ∏ k ∈ A, v k := by
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  exact mul_le_mul_of_nonneg_right ((integer_scale_reward_bounds L).2.2 A.card hA)
    (Finset.prod_nonneg hv)

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
