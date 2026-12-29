module

public import LeanPractice.PathOverlap.Internal.FiniteProbabilityKernels
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionProbability
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionGreenFunction
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

@[expose] def stepDisplacement {d : ℕ} (a : Fin d × Bool) : LatticeSite d :=
  Pi.single a.1 (if a.2 then (1 : ℤ) else -1)

@[expose] noncomputable def axisKernel {d : ℕ} (i : Fin d) : FiniteKernel (LatticeSite d) :=
  (1 / 2 : ℝ) • (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1 +
    AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) 1)

@[expose] noncomputable def simpleWalkKernel {d : ℕ} (_hd : 0 < d) : FiniteKernel (LatticeSite d) :=
  (1 / (d : ℝ)) • ∑ i : Fin d, axisKernel i

theorem walkPositionAt_endpoint_sum {d N : ℕ} (hd : 0 < d) (s : WalkSteps d N) :
    walkPositionAt hd s N (le_refl N) = ∑ k : Fin N, stepDisplacement (s k) := by
  ext i
  simp only [walkPositionAt, stepDisplacement, Pi.single_apply, Finset.sum_apply, Fin.is_lt, true_and]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : (s k).1 = i
  · simp only [h, ite_true]
  · simp only [h, Ne.symm h, ite_false]

theorem axisKernel_nonneg {d : ℕ} (i : Fin d) : ∀ x, 0 ≤ (axisKernel i).coeff x := by
  unfold axisKernel
  apply finiteKernel_smul_nonneg _ (by norm_num)
  apply finiteKernel_add_nonneg
  · exact finiteKernel_single_nonneg _ zero_le_one
  · exact finiteKernel_single_nonneg _ zero_le_one

theorem axisKernel_mass {d : ℕ} (i : Fin d) : kernelMass (axisKernel i) = 1 := by
  simp only [axisKernel, kernelMass_smul, map_add, kernelMass_single]
  norm_num

theorem simpleWalkKernel_nonneg {d : ℕ} (hd : 0 < d) :
    ∀ x, 0 ≤ (simpleWalkKernel hd).coeff x := by
  unfold simpleWalkKernel
  apply finiteKernel_smul_nonneg _ (by positivity)
  exact finiteKernel_sum_nonneg Finset.univ axisKernel (fun i _ => axisKernel_nonneg i)

theorem simpleWalkKernel_mass {d : ℕ} (hd : 0 < d) : kernelMass (simpleWalkKernel hd) = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [simpleWalkKernel, kernelMass_smul, axisKernel_mass, hd0]

theorem simpleWalkKernel_steps {d : ℕ} (hd : 0 < d) :
    simpleWalkKernel hd = ∑ a : Fin d × Bool,
      AddMonoidAlgebra.single (stepDisplacement a) ((2 * (d : ℝ))⁻¹) := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, stepDisplacement, Bool.false_eq_true, ite_false, ite_true]
  unfold simpleWalkKernel axisKernel
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_add, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hc : (1 / (d : ℝ)) * (1 / 2) = (2 * (d : ℝ))⁻¹ := by ring
  rw [hc]

theorem simpleWalkKernel_pow {d : ℕ} (hd : 0 < d) (N : ℕ) :
    simpleWalkKernel hd ^ N = ∑ s : WalkSteps d N,
      AddMonoidAlgebra.single (walkPositionAt hd s N (le_refl N))
        (((2 * (d : ℝ))⁻¹) ^ N) := by
  classical
  rw [simpleWalkKernel_steps, Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro s _
  rw [AddMonoidAlgebra.prod_single]
  congr 1
  · exact (walkPositionAt_endpoint_sum hd s).symm
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem simpleWalkKernel_coeff {d : ℕ} (hd : 0 < d) (N : ℕ) (x : LatticeSite d) :
    (simpleWalkKernel hd ^ N).coeff x =
      (∑ s : WalkSteps d N,
        if walkPositionAt hd s N (le_refl N) = x then (1 : ℝ) else 0) /
        (2 * (d : ℝ)) ^ N := by
  classical
  rw [simpleWalkKernel_pow, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp only [one_mul, zero_mul, inv_pow]

@[expose] def negateWalk {d N : ℕ} : WalkSteps d N ≃ WalkSteps d N where
  toFun s j := ((s j).1, !(s j).2)
  invFun s j := ((s j).1, !(s j).2)
  left_inv s := by
    funext j
    simp only [Bool.not_not, Prod.eta]
  right_inv s := by
    funext j
    simp only [Bool.not_not, Prod.eta]

theorem negateWalk_apply {d N : ℕ} (s : WalkSteps d N) (j : Fin N) :
    negateWalk s j = ((s j).1, !(s j).2) := rfl

theorem negateWalk_endpoint {d N : ℕ} (hd : 0 < d) (s : WalkSteps d N) :
    walkPositionAt hd (negateWalk s) N (le_refl N) = -walkPositionAt hd s N (le_refl N) := by
  rw [walkPositionAt_endpoint_sum, walkPositionAt_endpoint_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ext i
  simp only [negateWalk_apply, stepDisplacement, Pi.single_apply, Pi.neg_apply]
  by_cases h : i = (s k).1
  · simp only [h, ite_true]
    have hsign (b : Bool) :
        (if (!b) = true then (1 : ℤ) else -1) = -(if b = true then (1 : ℤ) else -1) := by
      cases b <;> norm_num
    exact hsign (s k).2
  · simp only [h, ite_false, neg_zero]

theorem simpleWalkKernel_even_coeff_expand {d : ℕ} (hd : 0 < d) (N : ℕ) :
    (simpleWalkKernel hd ^ (2 * N)).coeff 0 =
      ∑ s : WalkSteps d N, ∑ t : WalkSteps d N,
        if walkPositionAt hd s N (le_refl N) + walkPositionAt hd t N (le_refl N) = 0
          then ((2 * (d : ℝ))⁻¹) ^ N * ((2 * (d : ℝ))⁻¹) ^ N else 0 := by
  classical
  rw [show 2 * N = N + N by omega, pow_add]
  simp_rw [simpleWalkKernel_pow]
  simp only [Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_comm]

theorem walkCollisionProbability_eq_return_coeff {d : ℕ} (hd : 0 < d) (N : ℕ) :
    walkCollisionProbability hd N = (simpleWalkKernel hd ^ (2 * N)).coeff 0 := by
  classical
  rw [simpleWalkKernel_even_coeff_expand]
  have hc : ((2 * (d : ℝ))⁻¹) ^ N * ((2 * (d : ℝ))⁻¹) ^ N =
      ((2 * (d : ℝ)) ^ (2 * N))⁻¹ := by
    rw [← pow_add, ← two_mul N, inv_pow]
  simp only [hc]
  unfold walkCollisionProbability
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_mul]
  rw [← (negateWalk (d := d) (N := N)).sum_comp
    (fun t : WalkSteps d N =>
      if walkPositionAt hd s N (le_refl N) + walkPositionAt hd t N (le_refl N) = 0
        then ((2 * (d : ℝ)) ^ (2 * N))⁻¹ else 0)]
  apply Finset.sum_congr rfl
  intro t _
  rw [negateWalk_endpoint]
  simp only [← sub_eq_add_neg, sub_eq_zero, ite_mul, one_mul, zero_mul]

theorem walkCollisionGreenFunction_identity {d : ℕ} (hd : 0 < d) :
    walkCollisionGreenFunction hd =
      ∑' j : ℕ+, ENNReal.ofReal
        ((∑ s : WalkSteps d (2 * (j : ℕ)),
          if walkPositionAt hd s (2 * (j : ℕ)) (le_refl (2 * (j : ℕ))) = 0
            then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ (2 * (j : ℕ))) := by
  unfold walkCollisionGreenFunction
  apply tsum_congr
  intro j
  rw [walkCollisionProbability_eq_return_coeff, simpleWalkKernel_coeff]

end
end LeanPractice.PathOverlap.Internal
