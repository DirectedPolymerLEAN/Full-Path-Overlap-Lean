module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.ScalarBounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! Finite directional comparisons. The initial sum includes duration zero;
every argument supplied to the positive-gap kernel is proved positive. -/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
public section

theorem directional_short_upper (K u : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hu : ∀ n, 0 ≤ u n)
    (hK : ∀ (n : ℕ), 0 < n → K n ≤ C / ((n : ℝ) + 1) ^ (3 / 2 : ℝ))
    (Q D r : ℕ) (hD : 2 * Q + 1 ≤ D) (hr : r ≤ Q) :
    (∑ t ∈ Finset.range (r + 1), u t * K (D - t)) ≤
      (3 * C / ((D : ℝ) + 1) ^ (3 / 2 : ℝ)) *
        ∑ t ∈ Finset.range (r + 1), u t := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  have ht' : t ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  have hgap : 0 < D - t := by omega
  have hscale : (D : ℝ) + 1 ≤ 2 * ((D - t : ℕ) + 1 : ℝ) := by
    exact_mod_cast (show D + 1 ≤ 2 * (D - t + 1) by omega)
  have hbound := (hK (D - t) hgap).trans
    (div_three_halves_scale_le C ((D : ℝ) + 1) ((D - t : ℕ) + 1 : ℝ)
      hC (by positivity) (by positivity) hscale)
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hbound (hu t)

theorem directional_full_lower (K u : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hu : ∀ n, 0 ≤ u n)
    (hK : ∀ (n : ℕ), 0 < n → c / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ K n)
    (Q D H : ℕ) (hQ : Q ≤ H) (hD : H + 1 ≤ D) :
    (c / ((D : ℝ) + 1) ^ (3 / 2 : ℝ)) *
        (∑ t ∈ Finset.range (Q + 1), u t) ≤
      ∑ t ∈ Finset.range (H + 1), u t * K (D - t) := by
  calc
    _ ≤ ∑ t ∈ Finset.range (Q + 1), u t * K (D - t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t ht
      have ht' : t ≤ Q := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
      have hgap : 0 < D - t := by omega
      have hsmall : ((D - t : ℕ) + 1 : ℝ) ≤ (D : ℝ) + 1 := by
        exact_mod_cast (show D - t + 1 ≤ D + 1 by omega)
      have hbound := (div_three_halves_antitone c ((D : ℝ) + 1)
        ((D - t : ℕ) + 1 : ℝ) hc (by positivity) (by positivity) hsmall).trans
          (hK (D - t) hgap)
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hbound (hu t)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.add_le_add_right hQ 1))
      intro t ht _
      have ht' : t ≤ H := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
      have hgap : 0 < D - t := by omega
      have hk0 : 0 ≤ K (D - t) :=
        (div_nonneg hc (Real.rpow_nonneg (by positivity) _)).trans (hK _ hgap)
      exact mul_nonneg (hu t) hk0

theorem directional_short_le (K u : ℕ → ℝ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hu : ∀ n, 0 ≤ u n)
    (hlo : ∀ (n : ℕ), 0 < n → c / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ K n)
    (hhi : ∀ (n : ℕ), 0 < n → K n ≤ C / ((n : ℝ) + 1) ^ (3 / 2 : ℝ))
    (Q D H r : ℕ) (hD : 2 * Q + 1 ≤ D) (hQ : Q ≤ H)
    (hDH : H + 1 ≤ D) (hr : r ≤ Q)
    (hU : 0 < ∑ t ∈ Finset.range (Q + 1), u t) :
    (∑ t ∈ Finset.range (r + 1), u t * K (D - t)) ≤
      ((3 * C / c) * ((∑ t ∈ Finset.range (r + 1), u t) /
        (∑ t ∈ Finset.range (Q + 1), u t))) *
          ∑ t ∈ Finset.range (H + 1), u t * K (D - t) := by
  let A := ∑ t ∈ Finset.range (r + 1), u t
  let B := ∑ t ∈ Finset.range (Q + 1), u t
  let P := ((D : ℝ) + 1) ^ (3 / 2 : ℝ)
  have hP : 0 < P := Real.rpow_pos_of_pos (by positivity) _
  have hA : 0 ≤ A := Finset.sum_nonneg (fun t _ => hu t)
  have hB : 0 < B := hU
  have hbeta : 0 ≤ (3 * C / c) * (A / B) := by positivity
  have he : (3 * C / P) * A = ((3 * C / c) * (A / B)) * ((c / P) * B) := by
    field_simp [hc.ne', hB.ne', hP.ne']
  calc
    _ ≤ (3 * C / P) * A := directional_short_upper K u C hC hu hhi Q D r hD hr
    _ = ((3 * C / c) * (A / B)) * ((c / P) * B) := he
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (directional_full_lower K u c hc.le hu hlo Q D H hQ hDH) hbeta

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
