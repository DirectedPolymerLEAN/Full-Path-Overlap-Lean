module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! A scalar form of the small-error estimate used before taking expectations. -/
namespace LeanPractice.PathOverlap.Internal
public section

theorem sqrt_sqrt_le_young (B C M A t : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ht : 0 < t) (hB : B ≤ C * M ^ 2 * A) :
    3 * Real.sqrt (Real.sqrt B) ≤
      t * Real.sqrt A + (9 * Real.sqrt C / (4 * t)) * M := by
  have hb := Real.sqrt_le_sqrt hB
  have heq : Real.sqrt (C * M ^ 2 * A) = Real.sqrt C * M * Real.sqrt A := by
    rw [Real.sqrt_mul (mul_nonneg hC (sq_nonneg M)), Real.sqrt_mul hC, Real.sqrt_sq hM]
  rw [heq] at hb
  let p := t * Real.sqrt A
  let q := (9 * Real.sqrt C / (4 * t)) * M
  have hp : 0 ≤ p := mul_nonneg ht.le (Real.sqrt_nonneg A)
  have hq : 0 ≤ q := mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg C))
    (mul_nonneg (by norm_num) ht.le)) hM
  have hcancel : 4 * p * q = 9 * Real.sqrt C * M * Real.sqrt A := by
    dsimp only [p, q]
    field_simp [ht.ne']
  have hs : Real.sqrt (Real.sqrt B) ^ 2 = Real.sqrt B := Real.sq_sqrt (Real.sqrt_nonneg B)
  have hs0 := Real.sqrt_nonneg (Real.sqrt B)
  change 3 * Real.sqrt (Real.sqrt B) ≤ p + q
  nlinarith only [hb, hs, hs0, hp, hq, hcancel, sq_nonneg (p - q)]

end
end LeanPractice.PathOverlap.Internal
