module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice counts for the two-dimensional blocks

The spatial sections of the block and the pair indicator in Lacoin (4.5) and
(4.7) use closed squares. These estimates count both endpoints on each axis.
-/

namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

/-- A closed square of integer radius at most R has at most 9 R² sites for R ≥ 1. -/
theorem card_block_spatial_box_le (x : Fin 2 → ℤ) (r : ℕ) (R : ℝ)
    (hR : 1 ≤ R) (hr : (r : ℝ) ≤ R) :
    ((Finset.Icc (fun j => x j - (r : ℤ)) (fun j => x j + (r : ℤ))).card : ℝ) ≤
      9 * R ^ 2 := by
  have side (j : Fin 2) :
      (Finset.Icc (x j - (r : ℤ)) (x j + (r : ℤ))).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  rw [Pi.card_Icc]
  simp only [side, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  calc
    _ ≤ (3 * R) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hr, hR]) 2
    _ = _ := by ring

/-- The same bound holds after restricting a finite set to a real radius in max norm. -/
theorem card_filter_spatial_distance_le (S : Finset (Fin 2 → ℤ)) (x : Fin 2 → ℤ)
    (R : ℝ) (hR : 1 ≤ R) :
    ((S.filter (fun y => ∀ j : Fin 2, |(x j : ℝ) - (y j : ℝ)| ≤ R)).card : ℝ) ≤
      9 * R ^ 2 := by
  refine le_trans ?_ (card_block_spatial_box_le x ⌊R⌋₊ R hR
    (Nat.floor_le (zero_le_one.trans hR)))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro y hy
  have hdist (j : Fin 2) : (x j - y j).natAbs ≤ ⌊R⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    exact (Finset.mem_filter.mp hy).2 j
  apply Finset.mem_Icc.mpr
  rw [Pi.le_def, Pi.le_def, ← forall_and]
  intro j
  have := hdist j
  omega

end
end LeanPractice.PathOverlap.Internal.LowTemperature
