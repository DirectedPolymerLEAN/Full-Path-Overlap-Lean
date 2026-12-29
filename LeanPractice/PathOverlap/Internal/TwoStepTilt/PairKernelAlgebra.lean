module

public import LeanPractice.PathOverlap.Internal.TwoStepTilt.PairKernel
public import LeanPractice.PathOverlap.Internal.FiniteKernelQuadraticForms
import LeanPractice.PathOverlap.WalkPinningTwoStepTiltLaws
import Mathlib.Tactic

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

/-- The signed first-order change in one modified pair. -/
@[expose] noncomputable def twoStepTiltDifferenceKernel (d : ℕ) :
    FiniteKernel (LatticeSite d) :=
  ((2 * (d : ℝ))⁻¹) ^ 2 •
    ((2 * (d : ℝ)) • (1 : FiniteKernel (LatticeSite d)) -
      ∑ a : Fin d × Bool,
        AddMonoidAlgebra.single (2 • stepDisplacement a) (1 : ℝ))

theorem stepDisplacement_opposite {d : ℕ} (a : Fin d × Bool) :
    stepDisplacement (a.1, !a.2) = -stepDisplacement a := by
  rcases a with ⟨i, b⟩
  cases b <;> ext j <;> simp only [stepDisplacement, Pi.single_apply, Pi.neg_apply, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] <;> split_ifs <;> norm_num

theorem simpleWalkKernel_square_steps {d : ℕ} (hd : 0 < d) :
    simpleWalkKernel hd ^ 2 =
      ∑ a : Fin d × Bool, ∑ b : Fin d × Bool,
        AddMonoidAlgebra.single (stepDisplacement a + stepDisplacement b)
          (((2 * (d : ℝ))⁻¹) ^ 2) := by
  rw [pow_two, simpleWalkKernel_steps, Finset.sum_mul]
  simp only [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, ← pow_two]

theorem twoStepTiltPairKernel_affine {d : ℕ} (hd : 0 < d) (t : ℝ) :
    twoStepTiltPairKernel hd t =
      simpleWalkKernel hd ^ 2 - t • twoStepTiltDifferenceKernel d := by
  classical
  let u : ℝ := ((2 * (d : ℝ))⁻¹) ^ 2
  have hterm (a b : Fin d × Bool) :
      AddMonoidAlgebra.single (stepDisplacement a + stepDisplacement b)
        (u * walkPinningTwoStepTiltPairFactor t a b) =
      (AddMonoidAlgebra.single (stepDisplacement a + stepDisplacement b) u :
        FiniteKernel (LatticeSite d)) +
        (if b = a then AddMonoidAlgebra.single (2 • stepDisplacement a) (u * t) else 0) -
        (if b = (a.1, !a.2) then AddMonoidAlgebra.single 0 (u * t) else 0) := by
    rw [twoStepTiltPairFactor_eq_indicators]
    have hr : u * (1 + (if b = a then t else 0) -
        (if b = (a.1, !a.2) then t else 0)) =
        u + (if b = a then u * t else 0) -
          (if b = (a.1, !a.2) then u * t else 0) := by split_ifs <;> ring
    rw [hr, AddMonoidAlgebra.single_sub, AddMonoidAlgebra.single_add]
    congr 1
    · congr 1
      split_ifs with h
      · subst b; rw [two_nsmul]
      · simp only [AddMonoidAlgebra.single_zero]
    · split_ifs with h
      · subst b; rw [stepDisplacement_opposite, add_neg_cancel]
      · simp only [AddMonoidAlgebra.single_zero]
  unfold twoStepTiltPairKernel
  change (∑ a : Fin d × Bool, ∑ b : Fin d × Bool,
    AddMonoidAlgebra.single (stepDisplacement a + stepDisplacement b)
      (u * walkPinningTwoStepTiltPairFactor t a b)) = _
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← simpleWalkKernel_square_steps hd]
  unfold twoStepTiltDifferenceKernel
  ext x
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
 AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, AddMonoidAlgebra.one_def]
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  simp only [mul_ite, mul_one, mul_zero]
  have hs : (∑ a : Fin d × Bool, if 2 * stepDisplacement a = x then u * t else 0) =
      (∑ a : Fin d × Bool, if 2 * stepDisplacement a = x then (1 : ℝ) else 0) * (u * t) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp only [one_mul, zero_mul]
  rw [hs]
  dsimp only [u]
  split_ifs <;> ring


/-- A coordinate difference used only in the finite quadratic decomposition. -/
@[expose] noncomputable def twoStepTiltAxisDifference {d : ℕ} (i : Fin d) :
    FiniteKernel (LatticeSite d) :=
  1 - AddMonoidAlgebra.single (Pi.single i (2 : ℤ)) (1 : ℝ)

theorem twoStepTiltDifferenceKernel_square_sum (d : ℕ) :
    twoStepTiltDifferenceKernel d = ((2 * (d : ℝ))⁻¹) ^ 2 •
      ∑ i : Fin d, twoStepTiltAxisDifference i * kernelReflect (twoStepTiltAxisDifference i) := by
  classical
  have hneg (i : Fin d) : -(Pi.single i (2 : ℤ) : LatticeSite d) = Pi.single i (-2 : ℤ) := by
    ext j
    simp only [Pi.neg_apply, Pi.single_apply]
    split_ifs <;> norm_num
  have hpair (i : Fin d) :
      twoStepTiltAxisDifference i * kernelReflect (twoStepTiltAxisDifference i) =
        (2 : ℝ) • (1 : FiniteKernel (LatticeSite d)) -
          (AddMonoidAlgebra.single (Pi.single i (-2 : ℤ)) (1 : ℝ) +
            AddMonoidAlgebra.single (Pi.single i (2 : ℤ)) (1 : ℝ)) := by
    unfold twoStepTiltAxisDifference
    rw [map_sub, map_one, kernelReflect_single, hneg]
    have hs : (AddMonoidAlgebra.single (Pi.single i (2 : ℤ)) (1 : ℝ) : FiniteKernel (LatticeSite d)) *
        AddMonoidAlgebra.single (Pi.single i (-2 : ℤ)) (1 : ℝ) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single]
      have hx : (Pi.single i (2 : ℤ) : LatticeSite d) + Pi.single i (-2 : ℤ) = 0 := by
        ext j
        simp only [Pi.add_apply, Pi.single_apply, Pi.zero_apply]
        split_ifs <;> norm_num
      rw [hx, mul_one, AddMonoidAlgebra.one_def]
    have he : ((1 : FiniteKernel (LatticeSite d)) -
        AddMonoidAlgebra.single (Pi.single i (2 : ℤ)) (1 : ℝ)) *
        (1 - AddMonoidAlgebra.single (Pi.single i (-2 : ℤ)) (1 : ℝ)) =
        1 + AddMonoidAlgebra.single (Pi.single i (2 : ℤ)) (1 : ℝ) *
          AddMonoidAlgebra.single (Pi.single i (-2 : ℤ)) (1 : ℝ) -
            (AddMonoidAlgebra.single (Pi.single i (-2 : ℤ)) (1 : ℝ) +
              AddMonoidAlgebra.single (Pi.single i (2 : ℤ)) (1 : ℝ)) := by ring
    rw [he, hs]
    module
  have hdisp (i : Fin d) (b : Bool) :
      2 • stepDisplacement (i, b) = Pi.single i (if b then (2 : ℤ) else -2) := by
    cases b <;> ext j <;>
      simp only [stepDisplacement, Pi.single_apply, Pi.smul_apply, Bool.false_eq_true,
        ite_false, ite_true] <;> split_ifs <;> norm_num
  have hsum : (∑ a : Fin d × Bool, AddMonoidAlgebra.single (2 • stepDisplacement a) (1 : ℝ)) =
      ∑ i : Fin d, ((AddMonoidAlgebra.single (Pi.single i (-2 : ℤ)) (1 : ℝ) :
        FiniteKernel (LatticeSite d)) + AddMonoidAlgebra.single (Pi.single i (2 : ℤ)) (1 : ℝ)) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hdisp, Bool.false_eq_true, ite_false, ite_true]
    apply Finset.sum_congr rfl
    intro i _
    exact add_comm _ _
  unfold twoStepTiltDifferenceKernel
  rw [hsum]
  simp_rw [hpair]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
  have hc : (∑ _i : Fin d, (2 : ℝ)) = 2 * (d : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hc]

end
end LeanPractice.PathOverlap.Internal
