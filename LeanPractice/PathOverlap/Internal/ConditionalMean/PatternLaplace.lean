module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.PatternWeights
import DirectedPolymer.Frozen.RenewalEquations.Self
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Finite multiplicative tilting for the literal conditional renewal patterns.
No first-return condition or restriction on additional walk meetings is used. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

theorem finite_weighted_exp_sum {ι : Type*} (S : Finset ι)
    (p f : ι → ℝ) (θ : ℝ) :
    (∏ i ∈ S, p i) * Real.exp (-θ * ∑ i ∈ S, f i) =
      ∏ i ∈ S, p i * Real.exp (-θ * f i) := by
  rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]

theorem tilted_source_weight_product {N : ℕ} (q : ℕ → ℝ) (θ : ℝ)
    (a : Fin (N + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) :
    (∏ k ∈ A, q (k.val - max a.val (walkPinningPreviousMarkedTime A k).val - 1)) *
        Real.exp (-θ * ∑ k ∈ A,
          (Real.sqrt ((k.val - max a.val (walkPinningPreviousMarkedTime A k).val : ℕ) : ℝ) - 1)) =
      ∏ k ∈ A, (fun n => q n * Real.exp (-θ * (Real.sqrt ((n + 1 : ℕ) : ℝ) - 1)))
        (k.val - max a.val (walkPinningPreviousMarkedTime A k).val - 1) := by
  rw [finite_weighted_exp_sum]
  apply Finset.prod_congr rfl
  intro k hk
  have hgap := conditional_gap_pos a A hA k hk
  have he : (k.val - max a.val (walkPinningPreviousMarkedTime A k).val - 1) + 1 =
      k.val - max a.val (walkPinningPreviousMarkedTime A k).val := by omega
  dsimp only
  rw [he]

/-- Exact normalized Laplace transform of the approved finite conditional law.
The sum contains (sqrt(gap)-1) for each positive gap, and is empty when a=b. -/
theorem conditional_renewal_laplace_eq_mass_ratio {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (a b : Fin (N + 1)) (hab : a ≤ b) (θ : ℝ) :
    walkPinningConditionalRenewalExpectation hd hd3 a b hab
      (fun A _ => Real.exp (-θ * ∑ k ∈ A,
        (Real.sqrt ((k.val - max a.val (walkPinningPreviousMarkedTime A k).val : ℕ) : ℝ) - 1))) =
      let q : ℕ → ℝ := fun n => walkCollisionProbability hd (n + 1) /
        (walkCollisionGreenFunction hd).toReal
      let qθ : ℕ → ℝ := fun n => q n * Real.exp (-θ * (Real.sqrt ((n + 1 : ℕ) : ℝ) - 1))
      DirectedPolymer.renewalMassFunction (fun _ g => qθ (g.val - 1))
        0 (b.val - a.val) (Nat.zero_le _) /
      DirectedPolymer.renewalMassFunction (fun _ g => q (g.val - 1))
        0 (b.val - a.val) (Nat.zero_le _) := by
  let q : ℕ → ℝ := fun n => walkCollisionProbability hd (n + 1) /
    (walkCollisionGreenFunction hd).toReal
  let qθ : ℕ → ℝ := fun n => q n * Real.exp (-θ * (Real.sqrt ((n + 1 : ℕ) : ℝ) - 1))
  change _ = DirectedPolymer.renewalMassFunction (fun _ g => qθ (g.val - 1))
      0 (b.val - a.val) (Nat.zero_le _) /
    DirectedPolymer.renewalMassFunction (fun _ g => q (g.val - 1))
      0 (b.val - a.val) (Nat.zero_le _)
  unfold walkPinningConditionalRenewalExpectation
  dsimp only
  apply congrArg₂ (fun x y : ℝ => x / y)
  · calc
      _ = ∑ A : {A : Finset ↥(Finset.Icc (1 : ℕ) N) //
          (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
            max a.val (A.sup (fun k => k.val)) = b.val},
          ∏ k ∈ A.val, qθ
            (k.val - max a.val (walkPinningPreviousMarkedTime A.val k).val - 1) := by
        apply Finset.sum_congr rfl
        intro A _
        have hA : ∀ k ∈ A.val, a.val < k.val := fun k hk => (A.property.1 k hk).1
        rw [actual_weight_eq_coefficients hd a A.val hA]
        exact tilted_source_weight_product q θ a A.val hA
      _ = _ := source_pattern_normalizer_eq_mass qθ a b hab
  · exact actual_pattern_normalizer_eq_mass hd a b hab

/-- A zero-length conditional interval has zero total reward, hence transform one. -/
theorem conditional_renewal_laplace_self {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (a : Fin (N + 1)) (θ : ℝ) :
    walkPinningConditionalRenewalExpectation hd hd3 a a le_rfl
      (fun A _ => Real.exp (-θ * ∑ k ∈ A,
        (Real.sqrt ((k.val - max a.val (walkPinningPreviousMarkedTime A k).val : ℕ) : ℝ) - 1))) = 1 := by
  rw [conditional_renewal_laplace_eq_mass_ratio]
  dsimp only
  simp only [Nat.sub_self, DirectedPolymer.renewalMassFunction_self, div_self one_ne_zero]

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
