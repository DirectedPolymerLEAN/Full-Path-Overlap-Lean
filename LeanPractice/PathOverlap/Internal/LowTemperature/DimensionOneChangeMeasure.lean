module

public import LeanPractice.PathOverlap.Internal.LowTemperature.FiniteBoxGeometry
public import DirectedPolymer.Frozen.FractionalMoments.WeightedHolder
import Mathlib.Tactic

/-! Ordinary square-root and literal-box cost calculations for the approved
dimension-one case. Hölder is the existing private-library theorem at one half.
Its two integrability inputs are supplied by the actual finite-tilt producers
in the dimension-one assembly, rather than added to the approved case type.
-/

open MeasureTheory
open scoped BigOperators Classical
universe u
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem integrable_sqrt_and_integral_sqrt_le_change_of_measure
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X g : Ω → ℝ)
    (hX : ∀ᵐ z ∂P, 0 ≤ X z) (hg : ∀ᵐ z ∂P, 0 < g z)
    (hinv : Integrable (fun z => (g z)⁻¹) P)
    (hprod : Integrable (fun z => g z * X z) P) :
    Integrable (fun z => Real.sqrt (X z)) P ∧
      (∫ z, Real.sqrt (X z) ∂P) ≤
        Real.sqrt (∫ z, (g z)⁻¹ ∂P) * Real.sqrt (∫ z, g z * X z ∂P) := by
  have hpower : Integrable (fun z => Real.rpow (g z) (-(1 / 2 : ℝ) / (1 - 1 / 2))) P := by
    norm_num only [show -(1 / 2 : ℝ) / (1 - 1 / 2) = -1 by norm_num,
      Real.rpow_eq_pow, Real.rpow_neg_one]
    exact hinv
  have h := DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure
    P X g (1 / 2) (by norm_num) (by norm_num) hX hg hpower hprod
  norm_num only [show -(1 / 2 : ℝ) / (1 - 1 / 2) = -1 by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.rpow_neg_one,
    Real.rpow_eq_pow, ← Real.sqrt_eq_rpow] at h
  exact h

theorem one_dimensional_box_card_mul_scale_sq_le (k : ℕ+) :
    let N : ℕ := (k : ℕ) ^ 8
    let M : ℕ := (k : ℕ) ^ 6
    let δ : ℝ := 1 / (2 * (k : ℝ) ^ 7)
    let A : Finset (ℕ+ × LatticeSite 1) := Finset.univ.image
      (fun q : ↥(Finset.Icc (1 : ℕ) N) × ↥(Finset.Icc (-(M : ℤ)) (M : ℤ)) =>
        ((⟨q.1.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp q.1.property).1⟩ : ℕ+), fun _ : Fin 1 => q.2.val))
    (A.card : ℝ) * δ ^ 2 ≤ 3 / 4 := by
  dsimp only
  have hcard := card_one_dimensional_physical_box ((k : ℕ) ^ 8) ((k : ℕ) ^ 6)
  dsimp only at hcard
  rw [hcard]
  norm_num only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr k.property
  have hk1 : 1 ≤ (k : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr k.property : 1 ≤ (k : ℕ))
  have h6 : 1 ≤ (k : ℝ) ^ 6 := one_le_pow₀ hk1
  have hupper : (k : ℝ) ^ 8 * (2 * (k : ℝ) ^ 6 + 1) ≤ 3 * (k : ℝ) ^ 14 := by
    calc
      _ ≤ (k : ℝ) ^ 8 * (2 * (k : ℝ) ^ 6 + (k : ℝ) ^ 6) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl h6) (pow_nonneg hk.le _)
      _ = _ := by ring
  calc
    _ ≤ (3 * (k : ℝ) ^ 14) * (1 / (2 * (k : ℝ) ^ 7)) ^ 2 :=
      mul_le_mul_of_nonneg_right hupper (sq_nonneg _)
    _ = 3 / 4 := by
      field_simp
      norm_num

end
end LeanPractice.PathOverlap.Internal.LowTemperature
