module

public import LeanPractice.PathOverlap.Internal.TwoStepTilt.PairKernel
public import LeanPractice.PathOverlap.Internal.TwoStepTilt.Gap
import LeanPractice.PathOverlap.Internal.PathConcatenation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal
public section

/-- The pair row sums make this algebraic kernel mass one for every real t. -/
theorem twoStepTiltPairKernel_mass {d : ℕ} (hd : 0 < d) (t : ℝ) :
    kernelMass (twoStepTiltPairKernel hd t) = 1 := by
  unfold twoStepTiltPairKernel
  simp only [map_sum, kernelMass_single, ← Finset.mul_sum, twoStepTiltPairFactor_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hm : (2 * (d : ℝ)) ≠ 0 := by positivity
  field_simp

theorem twoStepTiltPairKernel_nonneg {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    ∀ x, 0 ≤ (twoStepTiltPairKernel hd t).coeff x := by
  unfold twoStepTiltPairKernel
  apply finiteKernel_sum_nonneg
  intro a _
  apply finiteKernel_sum_nonneg
  intro b _
  exact finiteKernel_single_nonneg _
    (mul_nonneg (sq_nonneg _) (twoStepTiltPairFactor_pos hd t ht0 htd a b).le)

private noncomputable def tiltedEndpointKernel {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (N : ℕ) :
    FiniteKernel (LatticeSite d) :=
  ∑ s : WalkSteps d N, AddMonoidAlgebra.single (walkPositionAt hd s N le_rfl)
    (walkPinningTwoStepTiltDensity hd t ht0 htd s / (2 * (d : ℝ)) ^ N)

private theorem tiltedEndpointKernel_zero {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    tiltedEndpointKernel hd t ht0 htd 0 = 1 := by
  unfold tiltedEndpointKernel
  rw [Fintype.sum_unique]
  simp only [walkPinningTwoStepTiltDensity, Nat.reduceDiv, Fin.prod_univ_zero,
    pow_zero, div_one]
  have hz : walkPositionAt hd (default : WalkSteps d 0) 0 le_rfl = 0 := by
    funext i
    simp only [walkPositionAt, Fin.sum_univ_zero, Pi.zero_apply]
  rw [hz]
  rfl

private theorem tiltedEndpointKernel_append_even {d M R : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (hM : M % 2 = 0) :
    tiltedEndpointKernel hd t ht0 htd (M + R) =
      tiltedEndpointKernel hd t ht0 htd M * tiltedEndpointKernel hd t ht0 htd R := by
  let e : WalkSteps d M × WalkSteps d R ≃ WalkSteps d (M + R) := Fin.appendEquiv M R
  unfold tiltedEndpointKernel
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change AddMonoidAlgebra.single (walkPositionAt hd (Fin.append a b) (M + R) le_rfl)
    (walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.append a b) / (2 * (d : ℝ)) ^ (M + R)) = _
  rw [walkPositionAt_append_right hd a b R le_rfl,
    twoStepTiltDensity_append_even hd t ht0 htd hM,
    AddMonoidAlgebra.single_mul_single, pow_add, div_mul_div_comm]

private theorem tiltedEndpointKernel_one {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    tiltedEndpointKernel hd t ht0 htd 1 = simpleWalkKernel hd := by
  let e : WalkSteps d 1 ≃ Fin d × Bool := Equiv.funUnique (Fin 1) (Fin d × Bool)
  rw [simpleWalkKernel_steps]
  unfold tiltedEndpointKernel
  rw [← e.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  simp only [walkPinningTwoStepTiltDensity, Nat.reduceDiv, Fin.prod_univ_zero, pow_one, one_div]
  congr 1
  rw [walkPositionAt_endpoint_sum, Fin.sum_univ_one]
  rfl

private theorem tiltedEndpointKernel_two {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    tiltedEndpointKernel hd t ht0 htd 2 = twoStepTiltPairKernel hd t := by
  let e : WalkSteps d 2 ≃ (Fin d × Bool) × (Fin d × Bool) := finTwoArrowEquiv (Fin d × Bool)
  unfold tiltedEndpointKernel twoStepTiltPairKernel
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [walkPinningTwoStepTiltDensity, Nat.reduceDiv, Fin.prod_univ_one]
  congr 1
  · rw [walkPositionAt_endpoint_sum, Fin.sum_univ_two]
    rfl
  · change walkPinningTwoStepTiltPairFactor t a b / (2 * (d : ℝ)) ^ 2 = _
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_comm _ _

private theorem tiltedEndpointKernel_even {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (m : ℕ) :
    tiltedEndpointKernel hd t ht0 htd (2 * m) = twoStepTiltPairKernel hd t ^ m := by
  induction m with
  | zero => simpa only [Nat.mul_zero, pow_zero] using tiltedEndpointKernel_zero hd t ht0 htd
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega,
      tiltedEndpointKernel_append_even hd t ht0 htd (by omega : (2 * m) % 2 = 0),
      ih, tiltedEndpointKernel_two, pow_succ]

private theorem tiltedEndpointKernel_odd {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (m : ℕ) :
    tiltedEndpointKernel hd t ht0 htd (2 * m + 1) =
      twoStepTiltPairKernel hd t ^ m * simpleWalkKernel hd := by
  rw [tiltedEndpointKernel_append_even hd t ht0 htd (by omega : (2 * m) % 2 = 0),
    tiltedEndpointKernel_even, tiltedEndpointKernel_one]

theorem twoStepTiltBlockKernel_mass {d : ℕ} (hd : 0 < d) (t : ℝ) :
    kernelMass (twoStepTiltBlockKernel hd t) = 1 := by
  simp only [twoStepTiltBlockKernel, map_mul, map_pow, simpleWalkKernel_mass,
    twoStepTiltPairKernel_mass, one_pow, mul_one]

theorem twoStepTiltBlockKernel_nonneg {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    ∀ x, 0 ≤ (twoStepTiltBlockKernel hd t).coeff x := by
  exact finiteKernel_mul_nonneg _ _
    (finiteKernel_pow_nonneg _ (simpleWalkKernel_nonneg hd) 2)
    (twoStepTiltPairKernel_nonneg hd t ht0 htd)

private theorem weighted_transition_sum_coeff {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) (N : ℕ) (v : ι → LatticeSite d) (w : ι → ℝ) :
    (∑ i : ι, w i * simpleWalkTransitionProbability hd N (v i)) =
      (simpleWalkKernel hd ^ N * ∑ i : ι, AddMonoidAlgebra.single (v i) (w i)).coeff 0 := by
  rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [AddMonoidAlgebra.coeff_mul_single_apply, zero_add,
    ← simpleWalkTransitionProbability_eq_coeff, simpleWalkTransitionProbability_neg]
  exact mul_comm _ _

private theorem evenReturn_eq_endpoint_coeff {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (N : ℕ) :
    walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd N =
      (simpleWalkKernel hd ^ N * tiltedEndpointKernel hd t ht0 htd N).coeff 0 := by
  calc
    _ = ∑ s : WalkSteps d N,
        (walkPinningTwoStepTiltDensity hd t ht0 htd s / (2 * (d : ℝ)) ^ N) *
          simpleWalkTransitionProbability hd N (walkPositionAt hd s N le_rfl) := by
      unfold walkPinningTwoStepTiltEvenStartReturnProbability walkPinningTwoStepTiltExpectation
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun s _ => by ring)
    _ = _ := weighted_transition_sum_coeff hd N _ _

/-- Exact even-start return probabilities at even durations. -/
theorem twoStepTiltEvenReturn_even_coeff {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (m : ℕ) :
    walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (2 * m) =
      (twoStepTiltBlockKernel hd t ^ m).coeff 0 := by
  rw [evenReturn_eq_endpoint_coeff, tiltedEndpointKernel_even,
    twoStepTiltBlockKernel, mul_pow, ← pow_mul]

/-- One unpaired final step supplies the additional two ordinary-walk powers. -/
theorem twoStepTiltEvenReturn_odd_coeff {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (m : ℕ) :
    walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (2 * m + 1) =
      (simpleWalkKernel hd ^ 2 * twoStepTiltBlockKernel hd t ^ m).coeff 0 := by
  rw [evenReturn_eq_endpoint_coeff, tiltedEndpointKernel_odd,
    twoStepTiltBlockKernel, mul_pow, ← pow_mul]
  congr 1
  rw [pow_add, pow_one, pow_two]
  ring_nf

private theorem pairFactor_swap {d : ℕ} (t : ℝ) (a b : Fin d × Bool) :
    walkPinningTwoStepTiltPairFactor t a b = walkPinningTwoStepTiltPairFactor t b a := by
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  cases a <;> cases b <;>
    simp [walkPinningTwoStepTiltPairFactor, Prod.ext_iff, eq_comm]

private theorem pairFactor_column_sum {d : ℕ} (t : ℝ) (b : Fin d × Bool) :
    (∑ a : Fin d × Bool, walkPinningTwoStepTiltPairFactor t a b) = 2 * (d : ℝ) := by
  calc
    _ = ∑ a : Fin d × Bool, walkPinningTwoStepTiltPairFactor t b a :=
      Finset.sum_congr rfl (fun a _ => pairFactor_swap t a b)
    _ = _ := twoStepTiltPairFactor_sum t b

private theorem position_pair_first {d : ℕ} (hd : 0 < d) (v : WalkSteps d 2) :
    walkPositionAt hd v 1 (by omega) = stepDisplacement (v 0) := by
  funext i
  unfold walkPositionAt stepDisplacement
  rw [Fin.sum_univ_two]
  simp only [Pi.single_apply]
  change (if (0 : ℕ) < 1 ∧ (v 0).1 = i then (if (v 0).2 then (1 : ℤ) else -1) else 0) +
      (if (1 : ℕ) < 1 ∧ (v 1).1 = i then (if (v 1).2 then (1 : ℤ) else -1) else 0) =
        (if i = (v 0).1 then (if (v 0).2 then (1 : ℤ) else -1) else 0)
  simp only [Nat.zero_lt_one, true_and, lt_self_iff_false, false_and, ite_false, add_zero]
  by_cases h : (v 0).1 = i
  · simp only [h, ite_true]
  · simp only [h, Ne.symm h, ite_false]

/-- Integrating the preceding direction leaves one uniform step followed by a
fresh even-start law. This is an equality of actual finite sums. -/
private theorem tilt_tail_average {d n : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (H : LatticeSite d → ℝ) :
    walkPinningTwoStepTiltExpectation hd t ht0 htd
      (fun s : WalkSteps d (2 + n) =>
        H (walkPositionAt hd s (2 + n) le_rfl - walkPositionAt hd s 1 (by omega))) =
      (∑ b : Fin d × Bool, ∑ r : WalkSteps d n,
        walkPinningTwoStepTiltDensity hd t ht0 htd r *
          H (stepDisplacement b + walkPositionAt hd r n le_rfl)) /
        (2 * (d : ℝ)) ^ (n + 1) := by
  let e : WalkSteps d 2 × WalkSteps d n ≃ WalkSteps d (2 + n) := Fin.appendEquiv 2 n
  let e2 : WalkSteps d 2 ≃ (Fin d × Bool) × (Fin d × Bool) := finTwoArrowEquiv (Fin d × Bool)
  have hDpair (a b : Fin d × Bool) :
      walkPinningTwoStepTiltDensity hd t ht0 htd (e2.symm (a, b)) =
        walkPinningTwoStepTiltPairFactor t a b := by
    simp only [walkPinningTwoStepTiltDensity, Nat.reduceDiv, Fin.prod_univ_one]
    rfl
  have hs :
      (∑ s : WalkSteps d (2 + n), walkPinningTwoStepTiltDensity hd t ht0 htd s *
        H (walkPositionAt hd s (2 + n) le_rfl - walkPositionAt hd s 1 (by omega))) =
      (2 * (d : ℝ)) * (∑ b : Fin d × Bool, ∑ r : WalkSteps d n,
        walkPinningTwoStepTiltDensity hd t ht0 htd r *
          H (stepDisplacement b + walkPositionAt hd r n le_rfl)) := by
    calc
      _ = ∑ a : Fin d × Bool, ∑ b : Fin d × Bool, ∑ r : WalkSteps d n,
          walkPinningTwoStepTiltPairFactor t a b *
            (walkPinningTwoStepTiltDensity hd t ht0 htd r *
              H (stepDisplacement b + walkPositionAt hd r n le_rfl)) := by
        rw [← e.sum_comp, Fintype.sum_prod_type,
          ← e2.symm.sum_comp, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro r _
        change walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.append (e2.symm (a, b)) r) *
          H (walkPositionAt hd (Fin.append (e2.symm (a, b)) r) (2 + n) le_rfl -
            walkPositionAt hd (Fin.append (e2.symm (a, b)) r) 1 (by omega)) = _
        rw [twoStepTiltDensity_append_even hd t ht0 htd (by decide : 2 % 2 = 0),
          walkPositionAt_append_right hd (e2.symm (a, b)) r n le_rfl,
          walkPositionAt_append_left hd (e2.symm (a, b)) r 1 (by omega), hDpair,
          position_pair_first, walkPositionAt_endpoint_sum, Fin.sum_univ_two]
        change (walkPinningTwoStepTiltPairFactor t a b * walkPinningTwoStepTiltDensity hd t ht0 htd r) *
          H (stepDisplacement a + stepDisplacement b + walkPositionAt hd r n le_rfl - stepDisplacement a) = _
        rw [add_assoc, add_sub_cancel_left]
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        calc
          _ = ∑ b : Fin d × Bool, ∑ r : WalkSteps d n,
              (∑ a : Fin d × Bool, walkPinningTwoStepTiltPairFactor t a b) *
                (walkPinningTwoStepTiltDensity hd t ht0 htd r *
                  H (stepDisplacement b + walkPositionAt hd r n le_rfl)) := by
            apply Finset.sum_congr rfl
            intro b _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.sum_mul]
          _ = _ := by simp only [pairFactor_column_sum, ← Finset.mul_sum]
  unfold walkPinningTwoStepTiltExpectation
  rw [hs, show 2 + n = (n + 1) + 1 by omega, pow_succ]
  have hm : 2 * (d : ℝ) ≠ 0 := by positivity
  rw [mul_comm (2 * (d : ℝ)) _, mul_div_mul_right _ _ hm]

private theorem oddReturn_succ_eq_endpoint_coeff {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (n : ℕ) :
    walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (n + 1) =
      (simpleWalkKernel hd ^ (n + 1) *
        (simpleWalkKernel hd * tiltedEndpointKernel hd t ht0 htd n)).coeff 0 := by
  have hgap := twoStepTiltExpectation_prefix_transition_le (M := 1) (K := 2 + n) (N := 2 + n)
    hd t ht0 htd (by omega) le_rfl (fun _ : WalkSteps d 1 => (1 : ℝ))
  have hnot : ¬ Even (1 : ℕ) := by decide
  have hsub : 2 + n - 1 = n + 1 := by omega
  simp only [one_mul, twoStepTiltExpectation_one, hnot, ite_false, hsub] at hgap
  have hkernel :
      (∑ p : (Fin d × Bool) × WalkSteps d n,
        AddMonoidAlgebra.single (stepDisplacement p.1 + walkPositionAt hd p.2 n le_rfl)
          ((2 * (d : ℝ))⁻¹ *
            (walkPinningTwoStepTiltDensity hd t ht0 htd p.2 / (2 * (d : ℝ)) ^ n))) =
      simpleWalkKernel hd * tiltedEndpointKernel hd t ht0 htd n := by
    rw [Fintype.sum_prod_type, simpleWalkKernel_steps, tiltedEndpointKernel, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [AddMonoidAlgebra.single_mul_single]
  calc
    _ = walkPinningTwoStepTiltExpectation hd t ht0 htd
        (fun s : WalkSteps d (2 + n) => simpleWalkTransitionProbability hd (n + 1)
          (walkPositionAt hd s (2 + n) le_rfl - walkPositionAt hd s 1 (by omega))) := hgap.symm
    _ = (∑ b : Fin d × Bool, ∑ r : WalkSteps d n,
        walkPinningTwoStepTiltDensity hd t ht0 htd r *
          simpleWalkTransitionProbability hd (n + 1)
            (stepDisplacement b + walkPositionAt hd r n le_rfl)) /
        (2 * (d : ℝ)) ^ (n + 1) :=
      tilt_tail_average hd t ht0 htd (simpleWalkTransitionProbability hd (n + 1))
    _ = ∑ p : (Fin d × Bool) × WalkSteps d n,
        ((2 * (d : ℝ))⁻¹ *
          (walkPinningTwoStepTiltDensity hd t ht0 htd p.2 / (2 * (d : ℝ)) ^ n)) *
            simpleWalkTransitionProbability hd (n + 1)
              (stepDisplacement p.1 + walkPositionAt hd p.2 n le_rfl) := by
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro r _
      simp only [pow_succ, div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [weighted_transition_sum_coeff hd (n + 1), hkernel]

/-- Odd-duration returns after an odd start agree with the even-start coefficient. -/
theorem twoStepTiltOddReturn_odd_coeff {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (m : ℕ) :
    walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (2 * m + 1) =
      (simpleWalkKernel hd ^ 2 * twoStepTiltBlockKernel hd t ^ m).coeff 0 := by
  rw [oddReturn_succ_eq_endpoint_coeff, tiltedEndpointKernel_even,
    twoStepTiltBlockKernel, mul_pow, ← pow_mul]
  congr 1
  rw [pow_add, pow_one, pow_two]
  ring_nf

/-- Even-duration returns after an odd start have two unpaired ordinary steps. -/
theorem twoStepTiltOddReturn_even_coeff {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (m : ℕ) :
    walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (2 * m + 2) =
      (simpleWalkKernel hd ^ 4 * twoStepTiltBlockKernel hd t ^ m).coeff 0 := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega,
    oddReturn_succ_eq_endpoint_coeff, tiltedEndpointKernel_odd,
    twoStepTiltBlockKernel, mul_pow, ← pow_mul]
  congr 1
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, pow_add]
  ring_nf

end
end LeanPractice.PathOverlap.Internal
