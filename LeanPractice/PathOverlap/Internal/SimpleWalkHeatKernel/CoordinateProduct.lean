module

public import LeanPractice.PathOverlap.Internal.ThreeCoordinateWalk
public import LeanPractice.PathOverlap.Internal.FiniteKernelMixtures
import Mathlib.Tactic

/-! The product of one independent symmetric step in each coordinate. -/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

@[expose] noncomputable def coordinateProductKernel (d : ℕ) :
    FiniteKernel (LatticeSite d) := ∏ i : Fin d, axisKernel i

theorem coordinateProductKernel_nonneg (d : ℕ) :
    ∀ x, 0 ≤ (coordinateProductKernel d).coeff x := by
  exact finiteKernel_prod_nonneg Finset.univ axisKernel (fun i _ => axisKernel_nonneg i)

theorem coordinateProductKernel_mass (d : ℕ) :
    kernelMass (coordinateProductKernel d) = 1 := by
  simp only [coordinateProductKernel, map_prod, axisKernel_mass, Finset.prod_const_one]

theorem coordinateProductKernel_pow (d n : ℕ) :
    coordinateProductKernel d ^ n = ∑ r : Fin d → Fin (n + 1),
      AddMonoidAlgebra.single (fun i => 2 * (r i : ℤ) - (n : ℤ))
        (∏ i : Fin d, ((n.choose (r i : ℕ) : ℝ) / 2 ^ n)) := by
  classical
  rw [coordinateProductKernel, ← Finset.prod_pow]
  simp_rw [axisKernel_pow]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [AddMonoidAlgebra.prod_single]
  congr 1
  ext j
  simp only [Finset.sum_apply, Pi.single_apply]
  simp

theorem coordinateProductPosition_injective (d n : ℕ) :
    Function.Injective (fun r : Fin d → Fin (n + 1) =>
      (fun i => 2 * (r i : ℤ) - (n : ℤ) : LatticeSite d)) := by
  intro r s h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  dsimp only at hi
  omega

theorem coordinateProductKernel_even_le (d m : ℕ) (x : LatticeSite d) :
    (coordinateProductKernel d ^ (2 * m)).coeff x ≤ normalizedCentralBinomial m ^ d := by
  classical
  rw [coordinateProductKernel_pow]
  apply finiteKernel_coeff_sum_single_le _ (coordinateProductPosition_injective d (2 * m)) _ _
    (pow_nonneg (normalizedCentralBinomial_nonneg m) d)
  intro r
  calc
    _ ≤ ∏ _i : Fin d, normalizedCentralBinomial m := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact div_nonneg (Nat.cast_nonneg _) (by positivity)
      · intro i _
        exact evenBinomialWeight_le_central m (r i)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem coordinateProductKernel_pow_le (d n : ℕ) (x : LatticeSite d) :
    (coordinateProductKernel d ^ n).coeff x ≤ normalizedCentralBinomial (n / 2) ^ d := by
  have hn : n = 2 * (n / 2) + n % 2 := by omega
  conv_lhs => rw [hn, pow_add]
  have h := finiteKernel_mul_le_mass (coordinateProductKernel d ^ (2 * (n / 2)))
    (coordinateProductKernel d ^ (n % 2)) (normalizedCentralBinomial (n / 2) ^ d)
    (coordinateProductKernel_even_le d (n / 2))
    (finiteKernel_pow_nonneg _ (coordinateProductKernel_nonneg d) (n % 2)) x
  simpa only [map_pow, coordinateProductKernel_mass, one_pow, mul_one] using h

/-- Retaining just one order of the distinct coordinate axes gives a nonzero
coordinate-product component of a block of `d` simple-walk steps. -/
theorem simpleWalkKernel_dimension_block_dominates {d : ℕ} (hd : 0 < d)
    (x : LatticeSite d) :
    (((1 / (d : ℝ)) ^ d) • coordinateProductKernel d).coeff x ≤
      (simpleWalkKernel hd ^ d).coeff x := by
  classical
  have hsum : (coordinateProductKernel d).coeff x ≤
      (∑ w : Fin d → Fin d, ∏ j : Fin d, axisKernel (w j)).coeff x := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    change (∏ j : Fin d, axisKernel ((fun i : Fin d => i) j)).coeff x ≤ _
    apply Finset.single_le_sum
      (f := fun w : Fin d → Fin d => (∏ j : Fin d, axisKernel (w j)).coeff x)
      (a := fun j : Fin d => j)
    · intro w _
      exact finiteKernel_prod_nonneg Finset.univ (fun j => axisKernel (w j))
        (fun j _ => axisKernel_nonneg (w j)) x
    · exact Finset.mem_univ _
  have h := mul_le_mul_of_nonneg_left hsum
    (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ)) d)
  rw [simpleWalkKernel, smul_pow, Fintype.sum_pow]
  exact h

end
end LeanPractice.PathOverlap.Internal
