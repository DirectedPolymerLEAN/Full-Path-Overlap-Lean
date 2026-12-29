module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
Finite reciprocal-coefficient algebra for the conditional renewal proof.
These ordinary helpers do not assert a convolution or log-convexity result for
the actual renewal law; those applications remain separate producer obligations.
The sign induction is the finite form of Kaluza's reciprocal-series argument.
-/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

/-- Positive log-convex sequences have nondecreasing consecutive ratios. -/
theorem ratios_monotone_of_log_convex_sequence (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n)
    (hlog : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) :
    Monotone (fun n => a (n + 1) / a n) := by
  apply monotone_nat_of_le_succ
  intro n
  apply (div_le_div_iff₀ (ha n) (ha (n + 1))).2
  nlinarith only [hlog n]

/-- The nonconstant reciprocal coefficients of a positive log-convex sequence
have the required sign, in a finite convolution formulation. -/
theorem nonneg_of_log_convex_inverse_recursion (a b : ℕ → ℝ)
    (ha0 : a 0 = 1) (ha : ∀ n, 0 < a n)
    (hlog : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2))
    (hrec : ∀ n, b (n + 1) + ∑ j ∈ Finset.range n, b (j + 1) * a (n - j) = a (n + 1)) :
    ∀ n, 0 ≤ b (n + 1) := by
  have hratio := ratios_monotone_of_log_convex_sequence a ha hlog
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      have hb : b 1 = a 1 := by simpa using hrec 0
      rw [hb]
      exact (ha 1).le
    · have hsum : (∑ j ∈ Finset.range n, b (j + 1) * a (n - 1 - j)) = a n := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        rw [Finset.sum_range_succ]
        simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.sub_self, ha0, mul_one,
          add_comm] using hrec m
      have hbound : (∑ j ∈ Finset.range n, b (j + 1) * a (n - j)) ≤ a (n + 1) := by
        calc
          _ ≤ ∑ j ∈ Finset.range n,
              b (j + 1) * (a (n + 1) / a n * a (n - 1 - j)) := by
            apply Finset.sum_le_sum
            intro j hj
            have hjn := Finset.mem_range.mp hj
            have hk : n - 1 - j + 1 = n - j := by omega
            have hr := hratio (show n - 1 - j ≤ n by omega)
            have hstep : a (n - j) ≤ a (n + 1) / a n * a (n - 1 - j) := by
              simpa only [hk] using (div_le_iff₀ (ha (n - 1 - j))).1 hr
            exact mul_le_mul_of_nonneg_left hstep (ih j hjn)
          _ = a (n + 1) / a n * (∑ j ∈ Finset.range n, b (j + 1) * a (n - 1 - j)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = a (n + 1) := by rw [hsum, div_mul_cancel₀ _ (ha n).ne']
      linarith only [hrec n, hbound]

/-- A unit convolution with positive log-convex coefficients forces the other
sequence to decrease. The convolution identity is a local helper premise. -/
theorem antitone_of_log_convex_unit_convolution (a u : ℕ → ℝ)
    (ha0 : a 0 = 1) (ha : ∀ n, 0 < a n)
    (hlog : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2))
    (hconv : ∀ n, (∑ i ∈ Finset.range (n + 1), u i * a (n - i)) = 1) :
    Antitone u := by
  have hu0 : u 0 = 1 := by simpa [ha0] using hconv 0
  let b : ℕ → ℝ := fun k => u (k - 1) - u k
  have hrec : ∀ n, b (n + 1) + ∑ j ∈ Finset.range n, b (j + 1) * a (n - j) = a (n + 1) := by
    intro n
    have hc0 := hconv n
    have hc1 := hconv (n + 1)
    have hs : (∑ j ∈ Finset.range (n + 1), b (j + 1) * a (n - j)) = a (n + 1) := by
      dsimp only [b]
      simp_rw [Nat.add_sub_cancel, sub_mul]
      rw [Finset.sum_sub_distrib, hc0]
      have hshift : (∑ j ∈ Finset.range (n + 1), u (j + 1) * a (n - j)) = 1 - a (n + 1) := by
        rw [Finset.sum_range_succ'] at hc1
        simp only [Nat.add_sub_add_right, Nat.sub_zero, hu0, one_mul] at hc1
        linarith only [hc1]
      rw [hshift]
      ring
    rw [Finset.sum_range_succ] at hs
    simpa only [Nat.sub_self, ha0, mul_one, add_comm] using hs
  have hb := nonneg_of_log_convex_inverse_recursion a b ha0 ha hlog hrec
  apply antitone_nat_of_succ_le
  intro n
  have h := hb n
  dsimp only [b] at h
  simpa only [Nat.add_sub_cancel, sub_nonneg] using h

end
end LeanPractice.PathOverlap.Internal
