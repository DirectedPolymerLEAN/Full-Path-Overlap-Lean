module

public import LeanPractice.PathOverlap.Internal.TwoStepTilt.PairKernelQuadratic
import Mathlib.Tactic

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

private theorem stepDisplacement_coord_lower {d : ℕ} (a : Fin d × Bool) (i : Fin d) :
    (-1 : ℤ) ≤ stepDisplacement a i := by
  rcases a with ⟨j, b⟩
  cases b <;> simp only [stepDisplacement, Pi.single_apply, Bool.false_eq_true, ite_false, ite_true] <;>
    split_ifs <;> norm_num

theorem simpleWalkKernel_coeff_zero_of_coord_lt {d : ℕ} (hd : 0 < d)
    (x : LatticeSite d) (i : Fin d) (hx : x i < -1) :
    (simpleWalkKernel hd).coeff x = 0 := by
  classical
  rw [simpleWalkKernel_steps, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a _
  have hn : stepDisplacement a ≠ x := by
    intro h
    have ha := stepDisplacement_coord_lower a i
    rw [h] at ha
    omega
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hn, ite_false]

theorem simpleWalkKernel_square_coeff_zero_of_coord_lt {d : ℕ} (hd : 0 < d)
    (x : LatticeSite d) (i : Fin d) (hx : x i < -2) :
    (simpleWalkKernel hd ^ 2).coeff x = 0 := by
  classical
  rw [simpleWalkKernel_square_steps, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a _
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro b _
  have hn : stepDisplacement a + stepDisplacement b ≠ x := by
    intro h
    have ha := stepDisplacement_coord_lower a i
    have hb := stepDisplacement_coord_lower b i
    have hi := congrFun h i
    simp only [Pi.add_apply] at hi
    omega
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hn, ite_false]

theorem simpleWalkKernel_coeff_step_lower {d : ℕ} (hd : 0 < d) (a : Fin d × Bool) :
    (2 * (d : ℝ))⁻¹ ≤ (simpleWalkKernel hd).coeff (stepDisplacement a) := by
  classical
  rw [simpleWalkKernel_steps, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have h := Finset.single_le_sum
    (s := (Finset.univ : Finset (Fin d × Bool)))
    (f := fun b => (AddMonoidAlgebra.single (stepDisplacement b) ((2 * (d : ℝ))⁻¹) :
      FiniteKernel (LatticeSite d)).coeff (stepDisplacement a))
    (fun b _ => finiteKernel_single_nonneg _ (by positivity) _) (Finset.mem_univ a)
  simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_true] using h

theorem simpleWalkKernel_square_coeff_steps_lower {d : ℕ} (hd : 0 < d)
    (a b : Fin d × Bool) :
    ((2 * (d : ℝ))⁻¹) ^ 2 ≤
      (simpleWalkKernel hd ^ 2).coeff (stepDisplacement a + stepDisplacement b) := by
  classical
  rw [simpleWalkKernel_square_steps, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  let F (a' b' : Fin d × Bool) : ℝ :=
    (AddMonoidAlgebra.single (stepDisplacement a' + stepDisplacement b')
      (((2 * (d : ℝ))⁻¹) ^ 2) : FiniteKernel (LatticeSite d)).coeff
      (stepDisplacement a + stepDisplacement b)
  have hn (a' b' : Fin d × Bool) : 0 ≤ F a' b' :=
    finiteKernel_single_nonneg _ (sq_nonneg _) _
  have hi : F a b ≤ ∑ b' : Fin d × Bool, F a b' :=
    Finset.single_le_sum (fun b' _ => hn a b') (Finset.mem_univ b)
  have ho : (∑ b' : Fin d × Bool, F a b') ≤
      ∑ a' : Fin d × Bool, ∑ b' : Fin d × Bool, F a' b' :=
    Finset.single_le_sum (fun a' _ => Finset.sum_nonneg (fun b' _ => hn a' b')) (Finset.mem_univ a)
  have h := hi.trans ho
  simpa only [F, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_true,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] using h

private theorem stepDisplacement_false {d : ℕ} (i : Fin d) :
    stepDisplacement (i, false) = Pi.single i (-1 : ℤ) := rfl

theorem twoStepTilt_mu_axisDifference_coeff_pos {d : ℕ} (hd : 0 < d) (i : Fin d) :
    0 < (simpleWalkKernel hd * twoStepTiltAxisDifference i).coeff (Pi.single i (-1 : ℤ)) := by
  have hu : 0 < (2 * (d : ℝ))⁻¹ := inv_pos.2 (mul_pos (by norm_num) (Nat.cast_pos.2 hd))
  have hμ := simpleWalkKernel_coeff_step_lower hd (i, false)
  rw [stepDisplacement_false] at hμ
  have hz : (simpleWalkKernel hd).coeff
      ((Pi.single i (-1 : ℤ) : LatticeSite d) + -Pi.single i (2 : ℤ)) = 0 := by
    apply simpleWalkKernel_coeff_zero_of_coord_lt hd _ i
    norm_num [Pi.single_apply]
  rw [twoStepTiltAxisDifference, mul_sub, mul_one, AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, AddMonoidAlgebra.coeff_mul_single_apply, hz, mul_one, sub_zero]
  exact hu.trans_le hμ

theorem twoStepTilt_mu2_axisDifference_coeff_pos {d : ℕ} (hd : 0 < d) (i : Fin d) :
    0 < (simpleWalkKernel hd ^ 2 * twoStepTiltAxisDifference i).coeff (Pi.single i (-2 : ℤ)) := by
  have hu : 0 < (2 * (d : ℝ))⁻¹ := inv_pos.2 (mul_pos (by norm_num) (Nat.cast_pos.2 hd))
  have hμ := simpleWalkKernel_square_coeff_steps_lower hd (i, false) (i, false)
  rw [stepDisplacement_false] at hμ
  have hx : (Pi.single i (-1 : ℤ) : LatticeSite d) + Pi.single i (-1 : ℤ) = Pi.single i (-2 : ℤ) := by
    ext j
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> norm_num
  rw [hx] at hμ
  have hz : (simpleWalkKernel hd ^ 2).coeff
      ((Pi.single i (-2 : ℤ) : LatticeSite d) + -Pi.single i (2 : ℤ)) = 0 := by
    apply simpleWalkKernel_square_coeff_zero_of_coord_lt hd _ i
    norm_num [Pi.single_apply]
  rw [twoStepTiltAxisDifference, mul_sub, mul_one, AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, AddMonoidAlgebra.coeff_mul_single_apply, hz, mul_one, sub_zero]
  exact (sq_pos_of_pos hu).trans_le hμ

private theorem kernel_square_zero_pos_of_coeff_pos {G : Type*} [AddCommGroup G]
    (f : FiniteKernel G) (x : G) (hx : 0 < f.coeff x) :
    0 < (f * kernelReflect f).coeff 0 := by
  classical
  change 0 < kernelEnergy f
  rw [kernelEnergy, kernelPairing_eq_sum]
  have hmem : x ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hx.ne'
  have h : f.coeff x * f.coeff x ≤ ∑ y ∈ f.coeff.support, f.coeff y * f.coeff y :=
    Finset.single_le_sum (fun y _ => mul_self_nonneg _) hmem
  exact (mul_pos hx hx).trans_le h

theorem twoStepTiltBlockDifference_coeff_zero_pos {d : ℕ} (hd : 0 < d) :
    0 < (simpleWalkKernel hd ^ 2 * twoStepTiltDifferenceKernel d).coeff 0 := by
  classical
  rw [twoStepTiltBlockDifference_square_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hu : 0 < (2 * (d : ℝ))⁻¹ := inv_pos.2 (mul_pos (by norm_num) (Nat.cast_pos.2 hd))
  apply Finset.sum_pos'
  · intro i _
    exact kernelEnergy_nonneg _
  · refine ⟨⟨0, hd⟩, Finset.mem_univ _, ?_⟩
    apply kernel_square_zero_pos_of_coeff_pos _ (Pi.single (⟨0, hd⟩ : Fin d) (-1 : ℤ))
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_pos hu (twoStepTilt_mu_axisDifference_coeff_pos hd _)

theorem twoStepTiltGreenDifference_coeff_zero_pos {d : ℕ} (hd : 0 < d) :
    0 < ((simpleWalkKernel hd ^ 2 + simpleWalkKernel hd ^ 4) *
      (simpleWalkKernel hd ^ 2 * twoStepTiltDifferenceKernel d)).coeff 0 := by
  classical
  rw [twoStepTiltGreenDifference_square_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hu : 0 < (2 * (d : ℝ))⁻¹ := inv_pos.2 (mul_pos (by norm_num) (Nat.cast_pos.2 hd))
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  apply Finset.sum_pos'
  · intro i _
    exact add_nonneg (kernelEnergy_nonneg _) (kernelEnergy_nonneg _)
  · refine ⟨⟨0, hd⟩, Finset.mem_univ _, ?_⟩
    apply add_pos_of_pos_of_nonneg _ (kernelEnergy_nonneg _)
    apply kernel_square_zero_pos_of_coeff_pos _ (Pi.single (⟨0, hd⟩ : Fin d) (-2 : ℤ))
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_pos hu (twoStepTilt_mu2_axisDifference_coeff_pos hd _)

end
end LeanPractice.PathOverlap.Internal
