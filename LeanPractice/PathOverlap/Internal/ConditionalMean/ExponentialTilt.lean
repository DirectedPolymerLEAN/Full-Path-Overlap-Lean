module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.DefectiveBound
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# A defective exponential tilt of the positive-gap law

Coefficient `K n` denotes gap `n+1`. The tilted kernel is the literal product
with `exp(-a * (sqrt(gap)-1))`; no new source-facing definition is introduced.
-/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- Concavity of the square root at three consecutive nonnegative arguments. -/
theorem sqrt_add_two_le_two_sqrt_add_one (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt x + Real.sqrt (x + 2) ≤ 2 * Real.sqrt (x + 1) := by
  have h0 := Real.sq_sqrt hx
  have h1 := Real.sq_sqrt (show 0 ≤ x + 1 by linarith only [hx])
  have h2 := Real.sq_sqrt (show 0 ≤ x + 2 by linarith only [hx])
  have hs : (Real.sqrt x + Real.sqrt (x + 2)) ^ 2 ≤
      (2 * Real.sqrt (x + 1)) ^ 2 := by
    nlinarith only [h0, h1, h2, sq_nonneg (Real.sqrt x - Real.sqrt (x + 2))]
  exact (sq_le_sq₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp hs

/-- A positive log-convex probability gap law remains positive, summable and
log-convex under the square-root tilt, and its total mass becomes strictly less
than one. The missing mass is produced, rather than assumed. -/
theorem square_root_tilt_properties (K : ℕ → ℝ)
    (hK : ∀ n, 0 < K n) (hKs : Summable K) (hKm : (∑' n, K n) = 1)
    (hlog : ∀ n, K (n + 1) ^ 2 ≤ K n * K (n + 2)) (a : ℝ) (ha : 0 < a) :
    let q : ℕ → ℝ := fun n =>
      K n * Real.exp (-a * (Real.sqrt ((n : ℝ) + 1) - 1))
    (∀ n, 0 < q n) ∧ Summable q ∧ (∑' n, q n) < 1 ∧
      (∀ n, q (n + 1) ^ 2 ≤ q n * q (n + 2)) := by
  let q : ℕ → ℝ := fun n =>
    K n * Real.exp (-a * (Real.sqrt ((n : ℝ) + 1) - 1))
  have hqpos (n : ℕ) : 0 < q n := mul_pos (hK n) (Real.exp_pos _)
  have hf (n : ℕ) : 0 ≤ Real.sqrt ((n : ℝ) + 1) - 1 := by
    apply sub_nonneg.mpr
    exact Real.one_le_sqrt.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hqle (n : ℕ) : q n ≤ K n := by
    have hexp : Real.exp (-a * (Real.sqrt ((n : ℝ) + 1) - 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (hf n))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (hK n).le
  have hqs : Summable q := hKs.of_nonneg_of_le (fun n => (hqpos n).le) hqle
  have hstrict : q 1 < K 1 := by
    have hexp : Real.exp (-a * (Real.sqrt 2 - 1)) < 1 :=
      Real.exp_lt_one_iff.mpr
        (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (sub_pos.mpr Real.one_lt_sqrt_two))
    have hmul := mul_lt_mul_of_pos_left hexp (hK 1)
    simpa only [q, Nat.cast_one, one_add_one_eq_two, mul_one] using hmul
  have hmass : (∑' n, q n) < 1 := by
    rw [← hKm]
    exact hqs.tsum_lt_tsum hqle hstrict hKs
  refine ⟨hqpos, hqs, hmass, ?_⟩
  intro n
  have hroot := sqrt_add_two_le_two_sqrt_add_one ((n : ℝ) + 1)
    (by positivity)
  have hexponents :
      (-a * (Real.sqrt ((n : ℝ) + 2) - 1)) +
        (-a * (Real.sqrt ((n : ℝ) + 2) - 1)) ≤
      (-a * (Real.sqrt ((n : ℝ) + 1) - 1)) +
        (-a * (Real.sqrt ((n : ℝ) + 3) - 1)) := by
    have he := mul_le_mul_of_nonneg_left hroot ha.le
    have he1 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    have he2 : (n : ℝ) + 1 + 2 = (n : ℝ) + 3 := by ring
    rw [he1, he2] at he
    linarith only [he]
  change (K (n + 1) * Real.exp (-a * (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) - 1))) ^ 2 ≤ _
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_two]
  have hn1 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
  have hn2 : (n : ℝ) + 2 + 1 = (n : ℝ) + 3 := by ring
  rw [hn1, hn2]
  calc
    (K (n + 1) * Real.exp (-a * (Real.sqrt ((n : ℝ) + 2) - 1))) ^ 2 =
        K (n + 1) ^ 2 * Real.exp
          ((-a * (Real.sqrt ((n : ℝ) + 2) - 1)) +
            (-a * (Real.sqrt ((n : ℝ) + 2) - 1))) := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    _ ≤ (K n * K (n + 2)) * Real.exp
          ((-a * (Real.sqrt ((n : ℝ) + 2) - 1)) +
            (-a * (Real.sqrt ((n : ℝ) + 2) - 1))) :=
      mul_le_mul_of_nonneg_right (hlog n) (Real.exp_pos _).le
    _ ≤ (K n * K (n + 2)) * Real.exp
          ((-a * (Real.sqrt ((n : ℝ) + 1) - 1)) +
            (-a * (Real.sqrt ((n : ℝ) + 3) - 1))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponents)
        (mul_pos (hK n) (hK (n + 2))).le
    _ = _ := by rw [Real.exp_add]; ring

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
