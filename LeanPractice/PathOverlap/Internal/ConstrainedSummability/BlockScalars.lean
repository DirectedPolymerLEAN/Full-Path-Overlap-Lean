module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.KernelTail
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic

/-! Scalar product and parameter choices for the terminal-block summation.
All constants here precede any block length, terminal time or visited set. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem block_product_rpow_identity {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (C A γ : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (w : ι → ℝ) (hw : ∀ j ∈ I, 0 ≤ w j) :
    (2 : ℝ) ^ I.card * (C * A ^ I.card * (∏ j ∈ I, w j)) ^ γ =
      C ^ γ * ∏ j ∈ I, (2 * A ^ γ * (w j) ^ γ) := by
  rw [Real.mul_rpow (mul_nonneg hC (pow_nonneg hA _)) (Finset.prod_nonneg hw),
    Real.mul_rpow hC (pow_nonneg hA _), ← Real.rpow_pow_comm hA γ I.card,
    ← Real.finsetProd_rpow I w hw γ]
  simp only [Finset.prod_mul_distrib, Finset.prod_const]
  ring

/-- Choose the parameter in the suppression estimate so that its eventual
block-gap power kernel has mass below one. The parameter precedes the scale. -/
theorem exists_suppression_parameter (C2 γ p : ℝ) (hC2 : 0 < C2)
    (hγ : 0 < γ) (hp : 1 < p) :
    ∃ η : ℝ, 0 < η ∧
      Summable (fun n : ℕ => (2 * (η * C2) ^ γ) * (n : ℝ) ^ (-p)) ∧
      (∑' n : ℕ, (2 * (η * C2) ^ γ) * (n : ℝ) ^ (-p)) < 1 := by
  let S : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-p)
  have hseries : Summable (fun n : ℕ => (n : ℝ) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith only [hp])
  have hS : 0 ≤ S := tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  let c : ℝ := 1 / (2 * (S + 1))
  have hc : 0 < c := by dsimp only [c]; positivity
  let η : ℝ := (c / 2) ^ γ⁻¹ / C2
  have hη : 0 < η := div_pos (Real.rpow_pos_of_pos (by positivity : 0 < c / 2) _) hC2
  have he : 2 * (η * C2) ^ γ = c := by
    have hcancel : η * C2 = (c / 2) ^ γ⁻¹ := by
      dsimp only [η]
      exact div_mul_cancel₀ _ hC2.ne'
    rw [hcancel, ← Real.rpow_mul (by positivity : 0 ≤ c / 2), inv_mul_cancel₀ hγ.ne',
      Real.rpow_one]
    ring
  refine ⟨η, hη, ?_, ?_⟩
  · exact hseries.mul_left _
  · simp_rw [he]
    rw [tsum_mul_left]
    change c * S < 1
    dsimp only [c]
    have hd : 0 < 2 * (S + 1) := by positivity
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_lt_iff₀ hd).mpr
    linarith only [hS]

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
