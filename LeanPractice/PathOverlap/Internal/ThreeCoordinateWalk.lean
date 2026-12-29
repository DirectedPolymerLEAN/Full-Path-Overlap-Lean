module

public import LeanPractice.PathOverlap.Internal.FiniteWalkKernels
public import LeanPractice.PathOverlap.Internal.RandomWalkBinomialBounds
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

theorem axisKernel_pow {d : ℕ} (i : Fin d) (n : ℕ) :
    axisKernel i ^ n = ∑ r : Fin (n + 1),
      AddMonoidAlgebra.single (Pi.single i (2 * (r : ℤ) - (n : ℤ)))
        ((n.choose (r : ℕ) : ℝ) / 2 ^ n) := by
  classical
  rw [axisKernel, smul_pow, add_pow, Finset.sum_range, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.natCast_def,
    AddMonoidAlgebra.single_mul_single, one_mul, add_zero, AddMonoidAlgebra.smul_single,
    smul_eq_mul]
  congr 1
  · ext j
    change (r : ℕ) • ((Pi.single i (1 : ℤ) : LatticeSite d) j) +
      (n - (r : ℕ)) • ((Pi.single i (-1 : ℤ) : LatticeSite d) j) =
      (Pi.single i (2 * (r : ℤ) - (n : ℤ)) : LatticeSite d) j
    simp only [Pi.single_apply, nsmul_eq_mul]
    have hr : (r : ℕ) ≤ n := by omega
    rw [Nat.cast_sub hr]
    split_ifs <;> ring
  · rw [one_div, div_eq_mul_inv, inv_pow]
    ring

@[expose] noncomputable def threeCoordinateKernel : FiniteKernel (LatticeSite 3) :=
  ∏ i : Fin 3, axisKernel i

theorem threeCoordinateKernel_nonneg :
    ∀ x, 0 ≤ threeCoordinateKernel.coeff x := by
  exact finiteKernel_prod_nonneg Finset.univ axisKernel (fun i _ => axisKernel_nonneg i)

theorem threeCoordinateKernel_mass : kernelMass threeCoordinateKernel = 1 := by
  simp only [threeCoordinateKernel, map_prod, axisKernel_mass, Finset.prod_const_one]

theorem threeCoordinateKernel_pow (n : ℕ) :
    threeCoordinateKernel ^ n = ∑ r : Fin 3 → Fin (n + 1),
      AddMonoidAlgebra.single (fun i => 2 * (r i : ℤ) - (n : ℤ))
        (∏ i : Fin 3, ((n.choose (r i : ℕ) : ℝ) / 2 ^ n)) := by
  classical
  rw [threeCoordinateKernel, ← Finset.prod_pow]
  simp_rw [axisKernel_pow]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [AddMonoidAlgebra.prod_single]
  congr 1
  ext j
  simp only [Finset.sum_apply, Pi.single_apply]
  simp

theorem threeCoordinatePosition_injective (n : ℕ) :
    Function.Injective (fun r : Fin 3 → Fin (n + 1) =>
      (fun i => 2 * (r i : ℤ) - (n : ℤ) : LatticeSite 3)) := by
  intro r s h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  dsimp only at hi
  omega

theorem evenBinomialWeight_le_central (m r : ℕ) :
    ((2 * m).choose r : ℝ) / 2 ^ (2 * m) ≤ normalizedCentralBinomial m := by
  have hp : (2 : ℝ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  rw [hp, normalizedCentralBinomial]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_centralBinom r m)
    (by positivity)

theorem threeCoordinateKernel_even_le (m : ℕ) (x : LatticeSite 3) :
    (threeCoordinateKernel ^ (2 * m)).coeff x ≤ normalizedCentralBinomial m ^ 3 := by
  classical
  rw [threeCoordinateKernel_pow]
  apply finiteKernel_coeff_sum_single_le _ (threeCoordinatePosition_injective (2 * m)) _ _
    (pow_nonneg (normalizedCentralBinomial_nonneg m) 3)
  intro r
  calc
    _ ≤ ∏ _i : Fin 3, normalizedCentralBinomial m := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact div_nonneg (Nat.cast_nonneg _) (by positivity)
      · intro i _
        exact evenBinomialWeight_le_central m (r i)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem threeCoordinateKernel_pow_le (n : ℕ) (x : LatticeSite 3) :
    (threeCoordinateKernel ^ n).coeff x ≤ normalizedCentralBinomial (n / 2) ^ 3 := by
  have hn : n = 2 * (n / 2) + n % 2 := by omega
  conv_lhs => rw [hn, pow_add]
  have h := finiteKernel_mul_le_mass (threeCoordinateKernel ^ (2 * (n / 2)))
    (threeCoordinateKernel ^ (n % 2)) (normalizedCentralBinomial (n / 2) ^ 3)
    (threeCoordinateKernel_even_le (n / 2))
    (finiteKernel_pow_nonneg _ threeCoordinateKernel_nonneg (n % 2)) x
  simpa only [map_pow, threeCoordinateKernel_mass, one_pow, mul_one] using h

end
end LeanPractice.PathOverlap.Internal
