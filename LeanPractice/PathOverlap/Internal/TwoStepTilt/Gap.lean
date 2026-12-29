module

public import LeanPractice.PathOverlap.Internal.TwoStepTilt.Symmetry
public import LeanPractice.PathOverlap.Internal.TwoStepTilt.Prefix
import LeanPractice.PathOverlap.Internal.TwoStepTilt.OddReturn
public import LeanPractice.PathOverlap.WalkPinningRenewal
import LeanPractice.PathOverlap.Internal.PathConcatenation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal
public section

private theorem tilted_gap_sum_append {d M R : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (F : WalkSteps d M → ℝ) :
    (∑ s : WalkSteps d (M + R), walkPinningTwoStepTiltDensity hd t ht0 htd s *
      (F (fun j => s (Fin.castAdd R j)) *
        simpleWalkTransitionProbability hd R
          (walkPositionAt hd s (M + R) le_rfl - walkPositionAt hd s M (Nat.le_add_right M R)))) =
    ∑ a : WalkSteps d M, ∑ b : WalkSteps d R,
      walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.append a b) *
        (F a * simpleWalkTransitionProbability hd R (walkPositionAt hd b R le_rfl)) := by
  let e : WalkSteps d M × WalkSteps d R ≃ WalkSteps d (M + R) := Fin.appendEquiv M R
  rw [← e.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.append a b) *
    (F (fun j => (Fin.append a b) (Fin.castAdd R j)) *
      simpleWalkTransitionProbability hd R
        (walkPositionAt hd (Fin.append a b) (M + R) le_rfl -
          walkPositionAt hd (Fin.append a b) M (Nat.le_add_right M R))) = _
  rw [walkPositionAt_append_right hd a b R le_rfl,
    walkPositionAt_append_left hd a b M le_rfl, add_sub_cancel_left]
  simp only [Fin.append_left]

theorem twoStepTiltExpectation_prefix_transition_even {d M R : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (hM : M % 2 = 0) (F : WalkSteps d M → ℝ) :
    walkPinningTwoStepTiltExpectation hd t ht0 htd
      (fun s : WalkSteps d (M + R) => F (fun j => s (Fin.castAdd R j)) *
        simpleWalkTransitionProbability hd R
          (walkPositionAt hd s (M + R) le_rfl - walkPositionAt hd s M (Nat.le_add_right M R))) =
    walkPinningTwoStepTiltExpectation hd t ht0 htd F *
      walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd R := by
  have hs := tilted_gap_sum_append (R := R) hd t ht0 htd F
  simp_rw [twoStepTiltDensity_append_even hd t ht0 htd hM] at hs
  have hfactor :
      (∑ a : WalkSteps d M, ∑ b : WalkSteps d R,
        (walkPinningTwoStepTiltDensity hd t ht0 htd a *
          walkPinningTwoStepTiltDensity hd t ht0 htd b) *
            (F a * simpleWalkTransitionProbability hd R (walkPositionAt hd b R le_rfl))) =
      (∑ a : WalkSteps d M, walkPinningTwoStepTiltDensity hd t ht0 htd a * F a) *
        (∑ b : WalkSteps d R, walkPinningTwoStepTiltDensity hd t ht0 htd b *
          simpleWalkTransitionProbability hd R (walkPositionAt hd b R le_rfl)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  unfold walkPinningTwoStepTiltEvenStartReturnProbability walkPinningTwoStepTiltExpectation
  rw [hs, hfactor, pow_add]
  exact (div_mul_div_comm _ _ _ _).symm

theorem twoStepTiltExpectation_prefix_transition_odd_suffix {d M R : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (hM : M % 2 = 1) (F : WalkSteps d M → ℝ) :
    walkPinningTwoStepTiltExpectation hd t ht0 htd
      (fun s : WalkSteps d (M + R) => F (fun j => s (Fin.castAdd R j)) *
        simpleWalkTransitionProbability hd R
          (walkPositionAt hd s (M + R) le_rfl - walkPositionAt hd s M (Nat.le_add_right M R))) =
    walkPinningTwoStepTiltExpectation hd t ht0 htd F *
      twoStepTiltSuffixTransitionAverage (n := R) hd t ht0 htd ((⟨0, hd⟩ : Fin d), true) := by
  have hm : (2 * (d : ℝ)) ≠ 0 := by positivity
  have hinner (a : WalkSteps d M) :
      (∑ b : WalkSteps d R,
        walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.cons (a ⟨M - 1, by omega⟩) b) *
          simpleWalkTransitionProbability hd R (walkPositionAt hd b R le_rfl)) =
      (2 * (d : ℝ)) ^ R *
        twoStepTiltSuffixTransitionAverage (n := R) hd t ht0 htd ((⟨0, hd⟩ : Fin d), true) := by
    have hc := twoStepTiltSuffixTransitionAverage_canonical (n := R) hd t ht0 htd
      (a ⟨M - 1, by omega⟩)
    unfold twoStepTiltSuffixTransitionAverage at hc
    exact (div_eq_iff (pow_ne_zero R hm)).mp hc |>.trans (mul_comm _ _)
  have hs := tilted_gap_sum_append (R := R) hd t ht0 htd F
  simp_rw [twoStepTiltDensity_append_odd hd t ht0 htd hM] at hs
  have hfactor :
      (∑ a : WalkSteps d M, ∑ b : WalkSteps d R,
        (walkPinningTwoStepTiltDensity hd t ht0 htd a *
          walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.cons (a ⟨M - 1, by omega⟩) b)) *
            (F a * simpleWalkTransitionProbability hd R (walkPositionAt hd b R le_rfl))) =
      (∑ a : WalkSteps d M, walkPinningTwoStepTiltDensity hd t ht0 htd a * F a) *
        ((2 * (d : ℝ)) ^ R *
          twoStepTiltSuffixTransitionAverage (n := R) hd t ht0 htd ((⟨0, hd⟩ : Fin d), true)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = (walkPinningTwoStepTiltDensity hd t ht0 htd a * F a) *
          (∑ b : WalkSteps d R,
            walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.cons (a ⟨M - 1, by omega⟩) b) *
              simpleWalkTransitionProbability hd R (walkPositionAt hd b R le_rfl)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun b _ => by ring)
      _ = _ := by rw [hinner]
  unfold walkPinningTwoStepTiltExpectation
  rw [hs, hfactor, pow_add]
  rw [mul_comm ((2 * (d : ℝ)) ^ R) _, ← mul_assoc,
    mul_div_mul_right _ _ (pow_ne_zero R hm), div_mul_eq_mul_div]

/-- Finite gap assembly, conditional only on a separately proved identification
of the literal odd return with the scalar pending-step suffix average. -/
theorem twoStepTiltExpectation_prefix_transition_le_of_odd_return {d M K N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (hodd : ∀ n : ℕ, walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd n =
      twoStepTiltSuffixTransitionAverage (n := n) hd t ht0 htd ((⟨0, hd⟩ : Fin d), true))
    (hMK : M < K) (hKN : K ≤ N) (F : WalkSteps d M → ℝ) :
    walkPinningTwoStepTiltExpectation hd t ht0 htd
      (fun s : WalkSteps d N => F (fun j => s (Fin.castLE (hMK.le.trans hKN) j)) *
        simpleWalkTransitionProbability hd (K - M)
          (walkPositionAt hd s K hKN - walkPositionAt hd s M (hMK.le.trans hKN))) =
    walkPinningTwoStepTiltExpectation hd t ht0 htd F *
      (if Even M then walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (K - M)
      else walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (K - M)) := by
  let G (v : WalkSteps d K) : ℝ := F (fun j => v (Fin.castLE hMK.le j)) *
    simpleWalkTransitionProbability hd (K - M)
      (walkPositionAt hd v K le_rfl - walkPositionAt hd v M hMK.le)
  have hpoint (s : WalkSteps d N) :
      F (fun j => s (Fin.castLE (hMK.le.trans hKN) j)) *
        simpleWalkTransitionProbability hd (K - M)
          (walkPositionAt hd s K hKN - walkPositionAt hd s M (hMK.le.trans hKN)) =
      G (fun j => s (Fin.castLE hKN j)) := by
    dsimp only [G]
    rw [walkPositionAt_prefix hd hKN s K le_rfl, walkPositionAt_prefix hd hKN s M hMK.le]
    rfl
  calc
    _ = walkPinningTwoStepTiltExpectation hd t ht0 htd
        (fun s : WalkSteps d N => G (fun j => s (Fin.castLE hKN j))) := by
      congr 1
      funext s
      exact hpoint s
    _ = walkPinningTwoStepTiltExpectation hd t ht0 htd G :=
      twoStepTiltExpectation_prefix_le hd t ht0 htd hKN G
    _ = _ := by
      obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le hMK.le
      dsimp only [G]
      rw [Nat.add_sub_cancel_left]
      by_cases hM : Even M
      · simp only [hM, ite_true]
        exact twoStepTiltExpectation_prefix_transition_even hd t ht0 htd (Nat.even_iff.mp hM) F
      · simp only [hM, ite_false]
        rw [hodd]
        exact twoStepTiltExpectation_prefix_transition_odd_suffix hd t ht0 htd (Nat.not_even_iff.mp hM) F

/-- The actual tilted finite expectation factors over a selected final gap.
Odd starting times retain the pending bias before the scalar symmetry is used. -/
theorem twoStepTiltExpectation_prefix_transition_le {d M K N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (hMK : M < K) (hKN : K ≤ N) (F : WalkSteps d M → ℝ) :
    walkPinningTwoStepTiltExpectation hd t ht0 htd
      (fun s : WalkSteps d N => F (fun j => s (Fin.castLE (hMK.le.trans hKN) j)) *
        simpleWalkTransitionProbability hd (K - M)
          (walkPositionAt hd s K hKN - walkPositionAt hd s M (hMK.le.trans hKN))) =
    walkPinningTwoStepTiltExpectation hd t ht0 htd F *
      (if Even M then walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (K - M)
      else walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (K - M)) := by
  exact twoStepTiltExpectation_prefix_transition_le_of_odd_return hd t ht0 htd
    (fun n => twoStepTiltOddStartReturnProbability_eq_suffix_of_prefix hd t ht0 htd
      (fun hMN F => twoStepTiltExpectation_prefix_le hd t ht0 htd hMN F) n)
    hMK hKN F

end
end LeanPractice.PathOverlap.Internal
