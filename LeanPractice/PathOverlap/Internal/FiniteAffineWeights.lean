module

public import LeanPractice.PathOverlap.Internal.OneVariableWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite positive sums under a single-site exponential change. -/

open Set
open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal
public section

theorem finite_positive_sum_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {W : ι → ℝ} (hW : ∀ t, 0 < W t) : 0 < ∑ t, W t :=
  Finset.sum_pos (fun t _ => hW t) Finset.univ_nonempty

theorem finite_restricted_ratio_mem {ι : Type*} [Fintype ι] [Nonempty ι]
    (H : ι → Prop) [DecidablePred H] {W : ι → ℝ} (hW : ∀ t, 0 < W t) :
    ((∑ t, if H t then W t else 0) / ∑ t, W t) ∈ Icc (0 : ℝ) 1 := by
  have hZ := finite_positive_sum_pos hW
  constructor
  · apply div_nonneg _ hZ.le
    exact Finset.sum_nonneg fun t _ => by split_ifs; exacts [(hW t).le, le_rfl]
  · apply (div_le_one hZ).2
    exact Finset.sum_le_sum fun t _ => by split_ifs; exacts [le_rfl, (hW t).le]

theorem finite_affine_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (H : ι → Prop) [DecidablePred H] {W : ι → ℝ} (hW : ∀ t, 0 < W t) (y : ℝ) :
    let Z := ∑ t, W t
    let α := (∑ t, if H t then W t else 0) / Z
    (∑ t, (if H t then y else 1) * W t) = Z * (1 - α + α * y) := by
  intro Z α
  let A := ∑ t, if H t then W t else 0
  have hZ : 0 < Z := finite_positive_sum_pos hW
  have hαZ : α * Z = A := div_mul_cancel₀ A hZ.ne'
  have hsum : (∑ t, (if H t then y else 1) * W t) = Z + (y - 1) * A := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> ring
  rw [hsum, ← hαZ]
  ring

theorem finite_ratio_regularization {ι : Type*} [Fintype ι] [Nonempty ι]
    {W : ι → ℝ} (hW : ∀ t, 0 < W t) (R : ι → ℝ) (δ : ℝ) :
    (∑ t, (W t / ∑ v, W v) * R t) + δ =
      (∑ t, W t * (R t + δ)) / ∑ v, W v := by
  have hZ := finite_positive_sum_pos hW
  have hsum : (∑ t, (W t / ∑ v, W v) * R t) =
      (∑ t, W t * R t) / ∑ v, W v := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    exact div_mul_eq_mul_div _ _ _
  rw [hsum]
  have hδ : δ = ((∑ t, W t) * δ) / ∑ t, W t := by field_simp
  conv_lhs => rhs; rw [hδ]
  rw [← add_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem probability_weight_factor {w Z B a : ℝ} (hZ : 0 < Z) (hB : 0 < B) :
    (w / Z) * (B / Z) ^ (-a) = w / (Z ^ (1 - a) * B ^ a) := by
  rw [Real.rpow_neg (div_nonneg hB.le hZ.le), Real.div_rpow hB.le hZ.le,
    Real.rpow_sub hZ, Real.rpow_one]
  have hZa : Z ^ a ≠ 0 := (Real.rpow_pos_of_pos hZ a).ne'
  have hBa : B ^ a ≠ 0 := (Real.rpow_pos_of_pos hB a).ne'
  field_simp

theorem affine_probability_weight_factor {w Z B y a α c : ℝ}
    (hZ : 0 < Z) (hB : 0 < B) (hy : 0 < y)
    (hα : α ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    (w * y) / ((Z * (1 - α + α * y)) ^ (1 - a) *
      (B * (1 - c + c * y)) ^ a) =
      (w / (Z ^ (1 - a) * B ^ a)) * oneVariableWeight a α c y := by
  rw [Real.mul_rpow hZ.le (affine_factor_pos hα hy).le,
    Real.mul_rpow hB.le (affine_factor_pos hc hy).le]
  unfold oneVariableWeight
  ring

end
end LeanPractice.PathOverlap.Internal
