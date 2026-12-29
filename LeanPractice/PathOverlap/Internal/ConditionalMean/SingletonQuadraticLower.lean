module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.QuadraticMeanDecomposition
import Mathlib.Tactic

/-! A selected interval gives a lower bound for the full negative quadratic mean. -/

open scoped BigOperators Classical
open LeanPractice.PathOverlap.Providers
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- Injectively retaining all steps of a selected positive gap bounds the full
negative quadratic mean from below. Nonnegative matrix entries and a zero
diagonal supply the signs of all omitted terms. -/
theorem singleton_quadratic_mean_ge_local {d N r : ℕ} (hd : 0 < d) (hr : 0 < r)
    (a : Fin (N + 1)) (k : ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), a.val < j.val)
    (hgap : k.val - a.val = r) (e : Fin r → Fin N) (he : Function.Injective e)
    (hinside : ∀ i, a.val ≤ (e i).val ∧ (e i).val < k.val)
    (M : Fin N → Fin N → ℝ) (hM : ∀ i j, 0 ≤ M i j) (hMd : ∀ i, M i i = 0) :
    let B : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
    let hB : ∀ j ∈ B, (0 : Fin (r + 1)).val < j.val :=
      fun j _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp j.property).1
    walkPinningTiltedExpectation hd (0 : Fin (r + 1)) B hB
        (fun s => -(∑ p : Fin r × Fin r, M (e p.1) (e p.2) * realStepDot (s p.1) (s p.2))) ≤
      walkPinningTiltedExpectation hd a {k} hA
        (fun s => -(∑ p : Fin N × Fin N, M p.1 p.2 * realStepDot (s p.1) (s p.2))) := by
  dsimp only
  rw [tilted_negative_quadratic_as_covariances (M := fun i j => M (e i) (e j)),
    tilted_negative_quadratic_as_covariances]
  apply Finset.sum_le_sum_of_injOn (fun p : Fin r × Fin r => (e p.1, e p.2))
  · intro p _ q _ h
    exact Prod.ext (he (congrArg Prod.fst h)) (he (congrArg Prod.snd h))
  · intro p _
    exact Finset.mem_univ _
  · intro p _
    by_cases hp : p.1 = p.2
    · rw [hp, hMd]
      simp only [neg_zero, zero_mul, le_refl]
    · have hep : e p.1 ≠ e p.2 := fun h => hp (he h)
      rw [tilted_expectation_one_interval_step_dot hd hr p.1 p.2 hp,
        tilted_expectation_singleton_dot_inside hd a k hA (e p.1) (e p.2) hep
          (hinside p.1) (hinside p.2), hgap]
  · intro p _ _
    by_cases hp : p.1 = p.2
    · rw [hp, hMd]
      simp only [neg_zero, zero_mul, le_refl]
    · rw [tilted_expectation_singleton_dot hd a k hA p.1 p.2 hp, hgap]
      have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
      have hden : 0 ≤ (((r + r : ℕ) : ℝ) - 1) := by
        rw [Nat.cast_add]
        linarith only [hr1]
      split_ifs
      · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hM p.1 p.2))
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hden)
      · rw [mul_zero]

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
