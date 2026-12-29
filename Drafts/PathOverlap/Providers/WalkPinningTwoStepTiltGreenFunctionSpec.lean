module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltEvenStartGreenFunction
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltOddStartGreenFunction
import LeanPractice.PathOverlap.WalkPinningTwoStepTiltLaws
import LeanPractice.PathOverlap.Internal.SimpleWalkHeatKernelUpper
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
Positivity and finiteness of the two approved positive-time Green functions.
All expectations below are the actual finite weighted sums.  The odd-start
quotient is estimated using its own positive conditioning-event probability.
-/

open scoped BigOperators Classical ENNReal
namespace LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal
public section

private theorem tilt_expectation_nonneg {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (F : WalkSteps d N → ℝ) (hF : ∀ s, 0 ≤ F s) :
    0 ≤ walkPinningTwoStepTiltExpectation hd t ht0 htd F := by
  unfold walkPinningTwoStepTiltExpectation
  apply div_nonneg
  · exact Finset.sum_nonneg (fun s _ =>
      mul_nonneg (twoStepTiltDensity_pos hd t ht0 htd s).le (hF s))
  · positivity

private theorem tilt_expectation_mono {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (F G : WalkSteps d N → ℝ) (hFG : ∀ s, F s ≤ G s) :
    walkPinningTwoStepTiltExpectation hd t ht0 htd F ≤
      walkPinningTwoStepTiltExpectation hd t ht0 htd G := by
  unfold walkPinningTwoStepTiltExpectation
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun s _ =>
    mul_le_mul_of_nonneg_left (hFG s) (twoStepTiltDensity_pos hd t ht0 htd s).le)

private theorem tilt_expectation_mul_const {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (F : WalkSteps d N → ℝ) (c : ℝ) :
    walkPinningTwoStepTiltExpectation hd t ht0 htd (fun s => F s * c) =
      walkPinningTwoStepTiltExpectation hd t ht0 htd F * c := by
  simp only [walkPinningTwoStepTiltExpectation, ← mul_assoc, ← Finset.sum_mul]
  ring

private theorem tilt_expectation_const {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (c : ℝ) :
    walkPinningTwoStepTiltExpectation (N := N) hd t ht0 htd (fun _ => c) = c := by
  simpa only [one_mul, twoStepTiltExpectation_one] using
    tilt_expectation_mul_const (N := N) hd t ht0 htd (fun _ => 1) c

private theorem tilt_expectation_pos {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (F : WalkSteps d N → ℝ) (hF : ∀ s, 0 ≤ F s)
    (s₀ : WalkSteps d N) (hpos : 0 < F s₀) :
    0 < walkPinningTwoStepTiltExpectation hd t ht0 htd F := by
  unfold walkPinningTwoStepTiltExpectation
  apply div_pos _ (by positivity)
  exact (mul_pos (twoStepTiltDensity_pos hd t ht0 htd s₀) hpos).trans_le
    (Finset.single_le_sum
      (fun s _ => mul_nonneg (twoStepTiltDensity_pos hd t ht0 htd s).le (hF s))
      (Finset.mem_univ s₀))

private theorem constant_first_position {d N : ℕ} (hd : 0 < d) (hN : 0 < N) :
    walkPositionAt hd (fun _ : Fin N => ((⟨0, hd⟩ : Fin d), true)) 1 (by omega) =
      (fun i : Fin d => if i = (⟨0, hd⟩ : Fin d) then (1 : ℤ) else 0) := by
  funext i
  unfold walkPositionAt
  rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
  · simp only [Nat.zero_lt_one, true_and, ite_true]
    simp only [eq_comm]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := by
      intro h
      apply hj
      exact Fin.ext h
    simp only [show ¬j.val < 1 by omega, false_and, ite_false]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem odd_event_expectation_pos {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (n : ℕ) :
    0 < walkPinningTwoStepTiltExpectation hd t ht0 htd
      (fun s : WalkSteps d (n + 1) =>
        if walkPositionAt hd s 1 (by omega) =
            (fun i : Fin d => if i = (⟨0, hd⟩ : Fin d) then (1 : ℤ) else 0) then
          1 else 0) := by
  apply tilt_expectation_pos hd t ht0 htd _ (by intro s; positivity)
    (fun _ => ((⟨0, hd⟩ : Fin d), true))
  rw [constant_first_position hd (by omega), ite_eq_left rfl]
  norm_num

private theorem even_return_nonneg {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (n : ℕ) :
    0 ≤ walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd n := by
  apply tilt_expectation_nonneg hd t ht0 htd
  intro s
  exact simpleWalkTransitionProbability_nonneg hd n _

private theorem odd_return_nonneg {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (n : ℕ) :
    0 ≤ walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd n := by
  unfold walkPinningTwoStepTiltOddStartReturnProbability
  apply div_nonneg _ (odd_event_expectation_pos hd t ht0 htd n).le
  apply tilt_expectation_nonneg hd t ht0 htd
  intro s
  split_ifs
  · exact simpleWalkTransitionProbability_nonneg hd n _
  · exact le_rfl

private theorem even_return_pos {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (n : ℕ) :
    0 < walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd n := by
  apply tilt_expectation_pos hd t ht0 htd _
    (fun s => (simpleWalkTransitionProbability_endpoint_pos hd s).le)
    (fun _ => ((⟨0, hd⟩ : Fin d), true))
  exact simpleWalkTransitionProbability_endpoint_pos hd _

private theorem even_return_upper {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (n : ℕ) (B : ℝ)
    (hB : ∀ x : LatticeSite d, simpleWalkTransitionProbability hd n x ≤ B) :
    walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd n ≤ B := by
  calc
    _ ≤ walkPinningTwoStepTiltExpectation (N := n) hd t ht0 htd (fun _ => B) :=
      tilt_expectation_mono hd t ht0 htd _ _ (fun s => hB _)
    _ = B := tilt_expectation_const hd t ht0 htd B

private theorem odd_return_upper {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (n : ℕ) (B : ℝ)
    (hB : ∀ x : LatticeSite d, simpleWalkTransitionProbability hd n x ≤ B) :
    walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd n ≤ B := by
  unfold walkPinningTwoStepTiltOddStartReturnProbability
  apply (div_le_iff₀ (odd_event_expectation_pos hd t ht0 htd n)).2
  calc
    _ ≤ walkPinningTwoStepTiltExpectation hd t ht0 htd
        (fun s : WalkSteps d (n + 1) =>
          (if walkPositionAt hd s 1 (by omega) =
              (fun i : Fin d => if i = (⟨0, hd⟩ : Fin d) then (1 : ℤ) else 0) then
            1 else 0) * B) := by
      apply tilt_expectation_mono hd t ht0 htd
      intro s
      split_ifs
      · simpa only [one_mul] using hB _
      · simp only [zero_mul, le_refl]
    _ = _ := by rw [tilt_expectation_mul_const, mul_comm]

private theorem odd_return_one_pos {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    0 < walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd 1 := by
  unfold walkPinningTwoStepTiltOddStartReturnProbability
  apply div_pos _ (odd_event_expectation_pos hd t ht0 htd 1)
  refine tilt_expectation_pos hd t ht0 htd _ ?_
    (fun _ => ((⟨0, hd⟩ : Fin d), true)) ?_
  · intro s
    split_ifs
    · exact simpleWalkTransitionProbability_nonneg hd 1 _
    · exact le_rfl
  · rw [constant_first_position hd (by omega), ite_eq_left rfl]
    have hdisp :
        walkPositionAt hd (fun _ : Fin 2 => ((⟨0, hd⟩ : Fin d), true)) 2 le_rfl -
          (fun i : Fin d => if i = (⟨0, hd⟩ : Fin d) then (1 : ℤ) else 0) =
            walkPositionAt hd (fun _ : Fin 1 => ((⟨0, hd⟩ : Fin d), true)) 1 le_rfl := by
      funext i
      simp only [Pi.sub_apply, walkPositionAt, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [eq_comm]
    rw [hdisp]
    exact simpleWalkTransitionProbability_endpoint_pos hd _

private theorem return_series_summable {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    Summable (fun n : ℕ+ =>
      walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (n : ℕ)) ∧
    Summable (fun n : ℕ+ =>
      walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (n : ℕ)) := by
  obtain ⟨C, _hC, hCbound⟩ := simple_walk_transition_probability_upper hd
  have hexp : -(d : ℝ) / 2 < -1 := by
    have hd3R : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    linarith
  have hsNat : Summable (fun n : ℕ => Real.rpow (n : ℝ) (-(d : ℝ) / 2)) :=
    Real.summable_nat_rpow.mpr hexp
  have hs : Summable (fun n : ℕ+ => C * Real.rpow ((n : ℕ) : ℝ) (-(d : ℝ) / 2)) :=
    (hsNat.comp_injective PNat.coe_injective).mul_left C
  constructor
  · exact Summable.of_nonneg_of_le (fun n => even_return_nonneg hd t ht0 htd n)
      (fun n => even_return_upper hd t ht0 htd n _ (hCbound n n.pos)) hs
  · exact Summable.of_nonneg_of_le (fun n => odd_return_nonneg hd t ht0 htd n)
      (fun n => odd_return_upper hd t ht0 htd n _ (hCbound n n.pos)) hs

/-- The literal even- and odd-start positive-time Green sums are positive and
finite in every fixed dimension at least three, including zero tilt. -/
theorem walk_pinning_two_step_tilt_green_functions_pos_finite {d : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    0 < walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd ∧
      walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd ≠ ∞ ∧
      0 < walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd ∧
      walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd ≠ ∞ := by
  obtain ⟨hse, hso⟩ := return_series_summable hd hd3 t ht0 htd
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ENNReal.ofReal_pos.mpr (even_return_pos hd t ht0 htd 1)).trans_le
      (ENNReal.le_tsum (f := fun n : ℕ+ => ENNReal.ofReal
        (walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (n : ℕ))) 1)
  · unfold walkPinningTwoStepTiltEvenStartGreenFunction
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n : ℕ+ => even_return_nonneg hd t ht0 htd n) hse]
    exact ENNReal.ofReal_ne_top
  · exact (ENNReal.ofReal_pos.mpr (odd_return_one_pos hd t ht0 htd)).trans_le
      (ENNReal.le_tsum (f := fun n : ℕ+ => ENNReal.ofReal
        (walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (n : ℕ))) 1)
  · unfold walkPinningTwoStepTiltOddStartGreenFunction
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n : ℕ+ => odd_return_nonneg hd t ht0 htd n) hso]
    exact ENNReal.ofReal_ne_top

end
end LeanPractice.PathOverlap.Providers
