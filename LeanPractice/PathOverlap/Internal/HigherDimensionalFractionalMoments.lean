module

public import LeanPractice.PathOverlap.Internal.SimpleWalkHeatKernelUpper
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
Parameter choices and finite first moments for the higher-dimensional argument.
These lemmas do not assert constrained fractional-moment summability.
-/

namespace LeanPractice.PathOverlap.Internal
public section

/-- In a fixed dimension at least five, an exponent can be chosen above any prescribed
lower bound below one while retaining the strict power threshold. -/
theorem exists_higher_dimensional_fractional_exponent_above {d : ℕ} (hd : 5 ≤ d)
    (b : ℝ) (hb : b < 1) :
    ∃ γ : ℝ, b < γ ∧ 0 < γ ∧ γ < 1 ∧ 2 < (d : ℝ) * γ / 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd4 : (4 : ℝ) < d := by exact_mod_cast (show 4 < d by omega)
  have hdiv : (4 : ℝ) / d < 1 := (div_lt_one hd0).2 hd4
  obtain ⟨γ, hγlo, hγhi⟩ := exists_between (max_lt hb hdiv)
  have hγb : b < γ := lt_of_le_of_lt (le_max_left _ _) hγlo
  have hγdiv : (4 : ℝ) / d < γ := lt_of_le_of_lt (le_max_right _ _) hγlo
  have hγ0 : 0 < γ := lt_trans (div_pos (by norm_num) hd0) hγdiv
  have hmul : (4 : ℝ) < γ * d := (div_lt_iff₀ hd0).1 hγdiv
  refine ⟨γ, hγb, hγ0, hγhi, ?_⟩
  linarith only [hmul]

/-- The admissible exponents can be chosen arbitrarily close to one from below. -/
theorem exists_higher_dimensional_fractional_exponent_close_to_one {d : ℕ}
    (hd : 5 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, 1 - ε < γ ∧ 0 < γ ∧ γ < 1 ∧ 2 < (d : ℝ) * γ / 2 := by
  exact exists_higher_dimensional_fractional_exponent_above hd (1 - ε) (by linarith)

/-- The actual collision probabilities have a finite first moment in each fixed
dimension at least five. -/
theorem summable_walk_collision_first_moment {d : ℕ} (hd : 0 < d) (hd5 : 5 ≤ d) :
    Summable (fun n : ℕ+ => (n : ℝ) * walkCollisionProbability hd n) := by
  obtain ⟨C, hC, hbound⟩ := simple_walk_transition_probability_upper hd
  have hdR : (5 : ℝ) ≤ d := Nat.cast_le.mpr hd5
  have he : -(d : ℝ) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num)
  have hdecay (n : ℕ+) :
      walkCollisionProbability hd n ≤ C * Real.rpow (n : ℝ) (-(d : ℝ) / 2) := by
    rw [walkCollisionProbability_eq_return_coeff]
    calc
      _ ≤ C * Real.rpow ((2 * (n : ℕ) : ℕ) : ℝ) (-(d : ℝ) / 2) := by
        simpa only [simpleWalkTransitionProbability_eq_coeff] using
          hbound (2 * (n : ℕ)) (Nat.mul_pos (by decide) n.pos) 0
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr n.pos) _ he
        exact_mod_cast (show (n : ℕ) ≤ 2 * (n : ℕ) by omega)
  have hsN : Summable (fun n : ℕ => (n : ℝ) ^ (1 - (d : ℝ) / 2)) :=
    Real.summable_nat_rpow.mpr (by linarith only [hdR])
  have hsP : Summable (fun n : ℕ+ => (n : ℝ) ^ (1 - (d : ℝ) / 2)) :=
    hsN.comp_injective (show Function.Injective (fun n : ℕ+ => (n : ℕ)) from
      Subtype.val_injective)
  apply (hsP.mul_left C).of_nonneg_of_le
    (fun n : ℕ+ => mul_nonneg (Nat.cast_nonneg (n : ℕ))
      (walkCollisionProbability_pos hd (n : ℕ)).le)
  intro n
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr n.pos
  calc
    _ ≤ (n : ℝ) * (C * Real.rpow (n : ℝ) (-(d : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (hdecay n) hnR.le
    _ = C * (n : ℝ) ^ (1 - (d : ℝ) / 2) := by
      change (n : ℝ) * (C * (n : ℝ) ^ (-(d : ℝ) / 2)) = _
      rw [show 1 - (d : ℝ) / 2 = 1 + (-(d : ℝ) / 2) by ring,
        Real.rpow_add hnR, Real.rpow_one]
      ring

/-- Normalizing the actual collision law preserves its finite first moment. -/
theorem summable_walk_pinning_renewal_first_moment {d : ℕ} (hd : 0 < d)
    (hd3 : 3 ≤ d) (hd5 : 5 ≤ d) :
    Summable (fun n : ℕ+ => (n : ℝ) * walkPinningRenewalKernel hd hd3 n) := by
  have hs := (summable_walk_collision_first_moment hd hd5).div_const
    (walkCollisionGreenFunction hd).toReal
  apply hs.congr
  intro n
  dsimp only [walkPinningRenewalKernel]
  ring

end
end LeanPractice.PathOverlap.Internal
