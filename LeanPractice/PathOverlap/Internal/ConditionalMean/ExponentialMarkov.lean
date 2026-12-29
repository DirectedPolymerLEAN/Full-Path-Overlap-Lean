module

public import LeanPractice.PathOverlap.WalkPinningConditionalLaws
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Exponential Markov and the deterministic conversion of the mean event. -/

open scoped BigOperators Classical
open LeanPractice.PathOverlap.Providers
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- The actual finite conditional renewal law obeys exponential Markov for a
lower-tail event. No integrability assumption is needed for this finite sum. -/
theorem conditional_renewal_exponential_markov {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (a b : Fin (N + 1)) (hab : a ≤ b)
    (T : (A : Finset ↥(Finset.Icc (1 : ℕ) N)) → (∀ k ∈ A, a.val < k.val) → ℝ)
    (s R : ℝ) (hs : 0 ≤ s) :
    walkPinningConditionalRenewalExpectation hd hd3 a b hab
        (fun A hA => if T A hA ≤ R then 1 else 0) ≤
      Real.exp (s * R) * walkPinningConditionalRenewalExpectation hd hd3 a b hab
        (fun A hA => Real.exp (-s * T A hA)) := by
  have hpoint (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (hA : ∀ k ∈ A, a.val < k.val) :
      (if T A hA ≤ R then (1 : ℝ) else 0) ≤
        Real.exp (-s * T A hA) * Real.exp (s * R) := by
    by_cases h : T A hA ≤ R
    · rw [ite_eq_left h, ← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      have hp := mul_nonneg hs (sub_nonneg.mpr h)
      nlinarith only [hp]
    · rw [ite_eq_right h]
      positivity
  have h := conditional_renewal_expectation_mono hd hd3 a b hab _ _ hpoint
  rw [conditional_renewal_expectation_mul_const] at h
  simpa only [mul_comm] using h

/-- The exact deterministic mean lower bound turns its lower-tail event into a
lower-tail event for the sum of square-root gap rewards. -/
theorem reward_le_of_mean_bound (T μ u X ℓ : ℝ) (hX : 0 < X) (hℓ : 0 < ℓ)
    (hlower : (Real.sqrt (X * ℓ))⁻¹ * T / 2 ≤ μ)
    (hupper : μ ≤ u * Real.sqrt ℓ) :
    T ≤ (2 * u) * Real.sqrt X * ℓ := by
  have hroot : 0 < Real.sqrt (X * ℓ) := Real.sqrt_pos.mpr (mul_pos hX hℓ)
  have hdiv : T / (2 * Real.sqrt (X * ℓ)) ≤ u * Real.sqrt ℓ := by
    have h := hlower.trans hupper
    convert h using 1; ring
  have h := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hroot)).mp hdiv
  calc
    T ≤ (u * Real.sqrt ℓ) * (2 * Real.sqrt (X * ℓ)) := h
    _ = ((2 * u) * Real.sqrt X) * (Real.sqrt ℓ) ^ 2 := by
      rw [Real.sqrt_mul hX.le]
      ring
    _ = _ := by rw [Real.sq_sqrt hℓ.le]

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
