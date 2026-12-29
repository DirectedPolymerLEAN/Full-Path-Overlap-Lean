module

public import LeanPractice.PathOverlap.Internal.FiniteKernelQuadraticForms
public import LeanPractice.PathOverlap.Internal.FiniteGreenVarianceWindow
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! The finite positive-time Green kernel and its exact averaging drift. -/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

theorem kernelReflect_axisKernel {d : ℕ} (i : Fin d) :
    kernelReflect (axisKernel i) = axisKernel i := by
  have h₁ : -(Pi.single i (1 : ℤ) : LatticeSite d) = Pi.single i (-1 : ℤ) := by
    ext j
    simp only [Pi.neg_apply, Pi.single_apply]
    split_ifs <;> norm_num
  have h₂ : -(Pi.single i (-1 : ℤ) : LatticeSite d) = Pi.single i (1 : ℤ) := by
    ext j
    simp only [Pi.neg_apply, Pi.single_apply]
    split_ifs <;> norm_num
  simp only [axisKernel, kernelReflect_smul, map_add, kernelReflect_single, h₁, h₂]
  rw [add_comm]

theorem kernelReflect_simpleWalkKernel {d : ℕ} (hd : 0 < d) :
    kernelReflect (simpleWalkKernel hd) = simpleWalkKernel hd := by
  simp only [simpleWalkKernel, kernelReflect_smul, map_sum, kernelReflect_axisKernel]

@[expose] noncomputable def finiteWalkGreenKernel {d : ℕ} (hd : 0 < d) (n₀ : ℕ) :
    FiniteKernel (LatticeSite d) :=
  ∑ j ∈ Finset.Icc (1 : ℕ) n₀, simpleWalkKernel hd ^ (2 * j)

theorem finiteWalkGreenKernel_zero {d : ℕ} (hd : 0 < d) : finiteWalkGreenKernel hd 0 = 0 := by
  simp only [finiteWalkGreenKernel, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]

theorem finiteWalkGreenKernel_succ {d : ℕ} (hd : 0 < d) (n₀ : ℕ) :
    finiteWalkGreenKernel hd (n₀ + 1) =
      finiteWalkGreenKernel hd n₀ + simpleWalkKernel hd ^ (2 * (n₀ + 1)) := by
  exact Finset.sum_Icc_succ_top (by omega : 1 ≤ n₀ + 1) _

theorem finiteWalkGreenKernel_nonneg {d : ℕ} (hd : 0 < d) (n₀ : ℕ) :
    ∀ x, 0 ≤ (finiteWalkGreenKernel hd n₀).coeff x :=
  finiteKernel_sum_nonneg _ _ (fun j _ => finiteKernel_pow_nonneg _ (simpleWalkKernel_nonneg hd) (2 * j))

theorem kernelMass_finiteWalkGreenKernel {d : ℕ} (hd : 0 < d) (n₀ : ℕ) :
    kernelMass (finiteWalkGreenKernel hd n₀) = (n₀ : ℝ) := by
  simp [finiteWalkGreenKernel, map_sum, map_pow, simpleWalkKernel_mass]

theorem kernelReflect_finiteWalkGreenKernel {d : ℕ} (hd : 0 < d) (n₀ : ℕ) :
    kernelReflect (finiteWalkGreenKernel hd n₀) = finiteWalkGreenKernel hd n₀ := by
  simp only [finiteWalkGreenKernel, map_sum, map_pow, kernelReflect_simpleWalkKernel]

theorem finiteWalkGreenKernel_diagonal {d : ℕ} (hd : 0 < d) (n₀ : ℕ+) :
    (finiteWalkGreenKernel hd (n₀ : ℕ)).coeff 0 = finiteCollisionGreen hd n₀ := by
  classical
  unfold finiteWalkGreenKernel finiteCollisionGreen
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_bij (fun j hj => (⟨j, by
    have h := (Finset.mem_Icc.mp hj).1
    omega⟩ : ℕ+)) ?_ ?_ ?_ ?_
  · intro j hj
    apply Finset.mem_Icc.mpr
    exact ⟨by exact_mod_cast (Finset.mem_Icc.mp hj).1,
      (PNat.coe_le_coe _ _).mp (Finset.mem_Icc.mp hj).2⟩
  · intro i hi j hj heq
    exact congrArg (fun k : ℕ+ => (k : ℕ)) heq
  · intro j hj
    refine ⟨(j : ℕ), Finset.mem_Icc.mpr ⟨j.pos, (PNat.coe_le_coe _ _).mpr (Finset.mem_Icc.mp hj).2⟩, ?_⟩
    exact PNat.coe_injective rfl
  · intro j hj
    exact (walkCollisionProbability_eq_return_coeff hd j).symm

theorem finiteWalkGreenKernel_shift {d : ℕ} (hd : 0 < d) (n₀ : ℕ) :
    simpleWalkKernel hd ^ 2 * finiteWalkGreenKernel hd n₀ - finiteWalkGreenKernel hd n₀ =
      simpleWalkKernel hd ^ (2 * (n₀ + 1)) - simpleWalkKernel hd ^ 2 := by
  induction n₀ with
  | zero => simp only [finiteWalkGreenKernel_zero, mul_zero, sub_self, zero_add, mul_one]
  | succ n ih =>
    rw [finiteWalkGreenKernel_succ]
    have hp : simpleWalkKernel hd ^ (2 * (n + 1 + 1)) =
        simpleWalkKernel hd ^ 2 * simpleWalkKernel hd ^ (2 * (n + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hp]
    linear_combination ih

theorem kernelPotential_walk_even_power {d : ℕ} (hd : 0 < d) (j : ℕ)
    (f : FiniteKernel (LatticeSite d)) :
    kernelPotential (simpleWalkKernel hd ^ (2 * j)) f = kernelEnergy (simpleWalkKernel hd ^ j * f) := by
  have h := kernelPotential_square (simpleWalkKernel hd ^ j) f (by
    rw [map_pow, kernelReflect_simpleWalkKernel])
  simpa only [← pow_mul, Nat.mul_comm j 2] using h

theorem finiteWalkGreen_potential_eq_sum {d : ℕ} (hd : 0 < d) (n₀ : ℕ)
    (f : FiniteKernel (LatticeSite d)) :
    kernelPotential (finiteWalkGreenKernel hd n₀) f =
      ∑ j ∈ Finset.Icc (1 : ℕ) n₀, kernelEnergy (simpleWalkKernel hd ^ j * f) := by
  unfold finiteWalkGreenKernel
  rw [kernelPotential_sum_left]
  exact Finset.sum_congr rfl (fun j _ => kernelPotential_walk_even_power hd j f)

theorem finiteWalkGreen_potential_nonneg {d : ℕ} (hd : 0 < d) (n₀ : ℕ)
    (f : FiniteKernel (LatticeSite d)) : 0 ≤ kernelPotential (finiteWalkGreenKernel hd n₀) f := by
  rw [finiteWalkGreen_potential_eq_sum]
  exact Finset.sum_nonneg (fun j _ => kernelEnergy_nonneg _)

theorem finiteWalkGreen_potential_bound {d : ℕ} (hd : 0 < d) (n₀ : ℕ)
    (f : FiniteKernel (LatticeSite d)) (M : ℝ) (hf : ∀ x, 0 ≤ f.coeff x)
    (hM : ∀ x, f.coeff x ≤ M) :
    kernelPotential (finiteWalkGreenKernel hd n₀) f ≤ (n₀ : ℝ) * M * kernelMass f := by
  simpa only [kernelMass_finiteWalkGreenKernel] using
    kernelPotential_le_mass (finiteWalkGreenKernel hd n₀) f M (finiteWalkGreenKernel_nonneg hd n₀) hf hM

theorem finiteWalkGreen_potential_averaging {d : ℕ} (hd : 0 < d) (n₀ : ℕ)
    (f : FiniteKernel (LatticeSite d)) :
    kernelPotential (finiteWalkGreenKernel hd n₀) (simpleWalkKernel hd * f) -
      kernelPotential (finiteWalkGreenKernel hd n₀) f =
        -kernelEnergy (simpleWalkKernel hd * f) +
          kernelEnergy (simpleWalkKernel hd ^ (n₀ + 1) * f) := by
  rw [kernelPotential_average _ _ _ (kernelReflect_simpleWalkKernel hd),
    ← kernelPotential_sub_left, finiteWalkGreenKernel_shift, kernelPotential_sub_left,
    kernelPotential_walk_even_power]
  have h : kernelPotential (simpleWalkKernel hd ^ 2) f = kernelEnergy (simpleWalkKernel hd * f) :=
    kernelPotential_square _ _ (kernelReflect_simpleWalkKernel hd)
  rw [h]
  ring

theorem finiteWalkGreen_potential_averaging_lower {d : ℕ} (hd : 0 < d) (n₀ : ℕ)
    (f : FiniteKernel (LatticeSite d)) :
    -kernelEnergy (simpleWalkKernel hd * f) ≤
      kernelPotential (finiteWalkGreenKernel hd n₀) (simpleWalkKernel hd * f) -
        kernelPotential (finiteWalkGreenKernel hd n₀) f := by
  rw [finiteWalkGreen_potential_averaging]
  exact le_add_of_nonneg_right (kernelEnergy_nonneg _)

end
end LeanPractice.PathOverlap.Internal
