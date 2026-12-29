module

public import LeanPractice.PathOverlap.WalkPinningTwoStepTiltLaws
public import LeanPractice.PathOverlap.WalkPinningRenewal
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic

/-!
# Exact negative moments of the two-step density

The pair calculation and product over disjoint pairs are the density-moment
calculation following Birkner--Sun (2010), printed page 430, equation (4.14).
These ordinary helpers use the approved finite-walk density, including its
unchanged last step at odd horizons. Mathlib supplies the real-power product
identity; no additional probabilistic premise is assumed.
-/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal
public section

@[expose] noncomputable def twoStepTiltPairPowerMean (d : ℕ) (q t : ℝ) : ℝ :=
  (2 * (d : ℝ) - 2 + (1 + t) ^ q + (1 - t) ^ q) / (2 * (d : ℝ))

private theorem opposite_ne {d : ℕ} (a : Fin d × Bool) : (a.1, !a.2) ≠ a := by
  rcases a with ⟨i, b⟩
  intro h
  have hb := congrArg Prod.snd h
  cases b <;> cases hb

private theorem pair_rpow_indicators {d : ℕ} (q t : ℝ) (a b : Fin d × Bool) :
    walkPinningTwoStepTiltPairFactor t a b ^ q =
      1 + (if b = a then (1 + t) ^ q - 1 else 0) +
        (if b = (a.1, !a.2) then (1 - t) ^ q - 1 else 0) := by
  unfold walkPinningTwoStepTiltPairFactor
  by_cases hba : b = a
  · subst b
    simp only [ite_true, (opposite_ne a).symm, ite_false, add_zero]
    ring
  · by_cases hbo : b = (a.1, !a.2)
    · simp only [ite_eq_right hba, ite_eq_left hbo, add_zero]
      ring
    · simp only [ite_eq_right hba, ite_eq_right hbo, Real.one_rpow, add_zero]

theorem twoStepTiltPairFactor_rpow_sum {d : ℕ} (q t : ℝ) (a : Fin d × Bool) :
    (∑ b : Fin d × Bool, walkPinningTwoStepTiltPairFactor t a b ^ q) =
      2 * (d : ℝ) - 2 + (1 + t) ^ q + (1 - t) ^ q := by
  simp_rw [pair_rpow_indicators]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem twoStepTiltDensity_rpow_average_even {d : ℕ} (hd : 0 < d)
    (q t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (m : ℕ) :
    (∑ s : WalkSteps d (m * 2), walkPinningTwoStepTiltDensity hd t ht0 htd s ^ q) /
      (2 * (d : ℝ)) ^ (m * 2) = twoStepTiltPairPowerMean d q t ^ m := by
  have hs : (∑ s : WalkSteps d (m * 2),
      walkPinningTwoStepTiltDensity hd t ht0 htd s ^ q) =
      (∑ a : Fin d × Bool, ∑ b : Fin d × Bool,
        walkPinningTwoStepTiltPairFactor t a b ^ q) ^ m := by
    calc
      _ = ∑ s : WalkSteps d (m * 2), ∏ k : Fin m,
          walkPinningTwoStepTiltPairFactor t
            (s ⟨2 * k.val, by omega⟩) (s ⟨2 * k.val + 1, by omega⟩) ^ q := by
        apply Finset.sum_congr rfl
        intro s _
        rw [twoStepTiltDensity_even_formula hd t ht0 htd m]
        exact (Real.finsetProd_rpow Finset.univ _
          (fun k _ => (twoStepTiltPairFactor_pos hd t ht0 htd _ _).le) q).symm
      _ = _ := sum_disjoint_pair_product m (fun a b =>
        walkPinningTwoStepTiltPairFactor t a b ^ q)
  rw [hs]
  simp_rw [twoStepTiltPairFactor_rpow_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [show m * 2 = 2 * m by omega, pow_mul, ← div_pow]
  apply congrArg (fun x : ℝ => x ^ m)
  unfold twoStepTiltPairPowerMean
  have hD : (2 * (d : ℝ)) ≠ 0 := by positivity
  field_simp

theorem twoStepTiltDensity_rpow_average {d N : ℕ} (hd : 0 < d)
    (q t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    (∑ s : WalkSteps d N, walkPinningTwoStepTiltDensity hd t ht0 htd s ^ q) /
      (2 * (d : ℝ)) ^ N = twoStepTiltPairPowerMean d q t ^ (N / 2) := by
  calc
    _ = (∑ s : WalkSteps d N,
        walkPinningTwoStepTiltDensity hd t ht0 htd
          (fun j : Fin (N / 2 * 2) =>
            s (Fin.castLE (by omega : N / 2 * 2 ≤ N) j)) ^ q) /
        (2 * (d : ℝ)) ^ N := by
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      rw [twoStepTiltDensity_eq_even_prefix hd t ht0 htd s]
    _ = (∑ s : WalkSteps d (N / 2 * 2),
        walkPinningTwoStepTiltDensity hd t ht0 htd s ^ q) /
        (2 * (d : ℝ)) ^ (N / 2 * 2) :=
      average_walk_prefix_le (M := N / 2 * 2) (N := N) hd (by omega)
        (fun u : WalkSteps d (N / 2 * 2) => walkPinningTwoStepTiltDensity hd t ht0 htd u ^ q)
    _ = _ := twoStepTiltDensity_rpow_average_even hd q t ht0 htd (N / 2)

theorem twoStepTiltPairPowerMean_nonneg {d : ℕ} (hd : 0 < d)
    (q t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    0 ≤ twoStepTiltPairPowerMean d q t := by
  have h := twoStepTiltDensity_rpow_average_even hd q t ht0 htd 1
  rw [pow_one] at h
  rw [← h]
  exact div_nonneg (Finset.sum_nonneg (fun s _ =>
    Real.rpow_nonneg (twoStepTiltDensity_pos hd t ht0 htd s).le q))
    (pow_pos (by positivity : 0 < 2 * (d : ℝ)) _).le

end
end LeanPractice.PathOverlap.Internal
