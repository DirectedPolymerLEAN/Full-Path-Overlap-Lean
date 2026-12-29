module

public import LeanPractice.PathOverlap.Internal.FiniteProbabilityKernels
public import LeanPractice.PathOverlap.Internal.RandomWalkBinomialBounds
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

variable {G : Type*} [AddCommGroup G]

theorem finiteKernel_binomial_mixture_le (ν ρ : FiniteKernel G) (q : ℝ)
    (hq : 0 ≤ q) (hρ : ∀ x, 0 ≤ ρ.coeff x) (hmass : kernelMass ρ = 1 - q)
    (B : ℕ → ℝ) (hB : ∀ k x, (ν ^ k).coeff x ≤ B k) (m : ℕ) (x : G) :
    ((q • ν + ρ) ^ m).coeff x ≤
      ∑ k ∈ Finset.range (m + 1), binomialWeight q k m * B k := by
  classical
  rw [add_pow, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_le_sum
  intro k _
  simp only [smul_pow, smul_mul_assoc, AddMonoidAlgebra.natCast_def,
    AddMonoidAlgebra.coeff_mul_single_zero, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul]
  have hb := finiteKernel_mul_le_mass (ν ^ k) (ρ ^ (m - k)) (B k) (hB k)
    (finiteKernel_pow_nonneg ρ hρ (m - k)) x
  rw [map_pow, hmass] at hb
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (pow_nonneg hq k)) (Nat.cast_nonneg (m.choose k) : (0 : ℝ) ≤ _)
  dsimp only [binomialWeight]
  nlinarith only [h]

theorem summable_nat_div_three (B : ℕ → ℝ) (hB0 : ∀ n, 0 ≤ B n) (hB : Summable B) :
    Summable (fun n : ℕ => B (n / 3)) := by
  have hp : Summable (fun p : ℕ × Fin 3 => B p.1) := by
    apply (summable_prod_of_nonneg (fun p : ℕ × Fin 3 => hB0 p.1)).mpr
    refine ⟨fun _ => Summable.of_finite, ?_⟩
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] using hB.mul_left 3
  have h := hp.comp_injective (Nat.divModEquiv 3).injective
  exact h

theorem finiteKernel_summable_of_three_step_mixture (μ ν ρ : FiniteKernel G) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hμ : ∀ x, 0 ≤ μ.coeff x)
    (hmassμ : kernelMass μ = 1) (hρ : ∀ x, 0 ≤ ρ.coeff x)
    (hmassρ : kernelMass ρ = 1 - q) (hblock : μ ^ 3 = q • ν + ρ)
    (B : ℕ → ℝ) (hB0 : ∀ k, 0 ≤ B k) (hB : Summable B)
    (hν : ∀ k x, (ν ^ k).coeff x ≤ B k) (x : G) :
    Summable (fun n : ℕ => (μ ^ n).coeff x) := by
  let M (m : ℕ) := ∑ k ∈ Finset.range (m + 1), binomialWeight q k m * B k
  have hM0 (m : ℕ) : 0 ≤ M m :=
    Finset.sum_nonneg fun k _ =>
      mul_nonneg (binomialWeight_nonneg q hq0.le hq1.le k m) (hB0 k)
  have hM : Summable M := summable_binomial_mixture q hq0 hq1 B hB0 hB
  have hμ3 (m : ℕ) (y : G) : (μ ^ (3 * m)).coeff y ≤ M m := by
    rw [pow_mul, hblock]
    exact finiteKernel_binomial_mixture_le ν ρ q hq0.le hρ hmassρ B hν m y
  apply (summable_nat_div_three M hM0 hM).of_nonneg_of_le
    (fun n => finiteKernel_pow_nonneg μ hμ n x)
  intro n
  have hn : n = 3 * (n / 3) + n % 3 := by omega
  conv_lhs => rw [hn, pow_add]
  have hb := finiteKernel_mul_le_mass (μ ^ (3 * (n / 3))) (μ ^ (n % 3)) (M (n / 3))
    (hμ3 (n / 3)) (finiteKernel_pow_nonneg μ hμ (n % 3)) x
  simpa only [map_pow, hmassμ, one_pow, mul_one] using hb

end
end LeanPractice.PathOverlap.Internal
