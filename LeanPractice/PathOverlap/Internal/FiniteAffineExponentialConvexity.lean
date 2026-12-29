module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Convexity of the logarithm of a finite affine exponential sum.
This is real-variable analysis of a finite vector, with no disorder or
polymer temperature domain. -/

open Set
open scoped BigOperators

namespace LeanPractice.PathOverlap.Internal
public section

private theorem log_sum_exp_affine_support {ι : Type*} [Fintype ι] [Nonempty ι]
    (A E : ι → ℝ) (x y : ℝ) :
    Real.log (∑ i, Real.exp (A i + x * E i)) +
      (y - x) * ((∑ i, Real.exp (A i + x * E i) * E i) / (∑ i, Real.exp (A i + x * E i))) ≤
      Real.log (∑ i, Real.exp (A i + y * E i)) := by
  classical
  let Z := ∑ i, Real.exp (A i + x * E i)
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hY : 0 < ∑ i, Real.exp (A i + y * E i) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  let w (i : ι) := Real.exp (A i + x * E i) / Z
  have hw : ∑ i, w i = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hZ.ne'
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := w) (p := fun i => Real.exp ((y - x) * E i))
    (fun i _ => div_nonneg (Real.exp_nonneg _) hZ.le) hw
    (fun i _ => Real.exp_pos _)
  simp only [smul_eq_mul, Real.log_exp] at hj
  have hp : (∑ i, w i * Real.exp ((y - x) * E i)) =
      (∑ i, Real.exp (A i + y * E i)) / Z := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [w]
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  have hl : (∑ i, w i * ((y - x) * E i)) =
      (y - x) * ((∑ i, Real.exp (A i + x * E i) * E i) / Z) := by
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [w]
    ring
  rw [hp, hl, Real.log_div hY.ne' hZ.ne'] at hj
  dsimp only [Z] at hj
  linarith only [hj]

theorem convexOn_log_sum_exp_affine {ι : Type*} [Fintype ι] [Nonempty ι] (A E : ι → ℝ) :
    ConvexOn ℝ univ (fun t : ℝ => Real.log (∑ i, Real.exp (A i + t * E i))) := by
  classical
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let z := a * x + b * y
  let m := (∑ i, Real.exp (A i + z * E i) * E i) / (∑ i, Real.exp (A i + z * E i))
  have hx := log_sum_exp_affine_support A E z x
  have hy := log_sum_exp_affine_support A E z y
  change Real.log (∑ i, Real.exp (A i + z * E i)) ≤ _
  calc
    _ = a * (Real.log (∑ i, Real.exp (A i + z * E i)) + (x - z) * m) +
        b * (Real.log (∑ i, Real.exp (A i + z * E i)) + (y - z) * m) := by
      have hb' : b = 1 - a := by linarith only [hab]
      rw [hb']
      dsimp only [z]
      rw [hb']
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)

end
end LeanPractice.PathOverlap.Internal
