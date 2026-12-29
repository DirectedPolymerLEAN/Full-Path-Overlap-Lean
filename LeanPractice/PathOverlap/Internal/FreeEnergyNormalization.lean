module

public import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The normalized logarithm equals the original logarithm minus the annealed term. -/

open scoped NNReal

namespace LeanPractice.PathOverlap.Internal

public section

theorem log_normalized_partition {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) (l : ℝ) :
    Real.log (Real.exp (-(N.val : ℝ) * l) * partitionFunction hd β η N.val) / (N.val : ℝ) =
      Real.log (partitionFunction hd β η N.val) / (N.val : ℝ) - l := by
  rw [Real.log_mul (Real.exp_pos _).ne' (partitionFunction_pos hd β η N.val).ne', Real.log_exp]
  have hN : (N.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr N.property).ne'
  field_simp
  ring

end
end LeanPractice.PathOverlap.Internal
