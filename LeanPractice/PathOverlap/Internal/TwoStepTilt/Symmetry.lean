module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltEvenStartReturnProbability
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltOddStartReturnProbability
public import LeanPractice.PathOverlap.WalkPinningTwoStepTiltLaws
public import LeanPractice.PathOverlap.Internal.FiniteWalkKernels
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal
public section

@[expose] def coordinatePermutedWalk {d N : ℕ} (σ : Equiv.Perm (Fin d)) :
    WalkSteps d N ≃ WalkSteps d N where
  toFun s j := (σ (s j).1, (s j).2)
  invFun s j := (σ.symm (s j).1, (s j).2)
  left_inv s := by funext j; simp only [Equiv.symm_apply_apply, Prod.eta]
  right_inv s := by funext j; simp only [Equiv.apply_symm_apply, Prod.eta]

@[expose] def coordinatePermutedSite {d : ℕ} (σ : Equiv.Perm (Fin d))
    (x : LatticeSite d) : LatticeSite d := fun i => x (σ.symm i)

theorem coordinatePermutedSite_injective {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Function.Injective (coordinatePermutedSite σ) := by
  intro x y h
  funext i
  have hi := congrFun h (σ i)
  simpa only [coordinatePermutedSite, Equiv.symm_apply_apply] using hi

theorem walkPositionAt_coordinatePermutedWalk {d N : ℕ} (hd : 0 < d)
    (σ : Equiv.Perm (Fin d)) (s : WalkSteps d N) (k : ℕ) (hk : k ≤ N) :
    walkPositionAt hd (coordinatePermutedWalk σ s) k hk =
      coordinatePermutedSite σ (walkPositionAt hd s k hk) := by
  funext i
  unfold walkPositionAt coordinatePermutedSite
  apply Finset.sum_congr rfl
  intro j _
  change (if j.val < k ∧ σ (s j).1 = i then (if (s j).2 then (1 : ℤ) else -1) else 0) = _
  simp only [← σ.eq_symm_apply]

theorem twoStepTiltPairFactor_coordinatePermutation {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (t : ℝ) (a b : Fin d × Bool) :
    walkPinningTwoStepTiltPairFactor t (σ a.1, a.2) (σ b.1, b.2) =
      walkPinningTwoStepTiltPairFactor t a b := by
  simp only [walkPinningTwoStepTiltPairFactor, σ.injective.eq_iff, Prod.ext_iff]

theorem twoStepTiltDensity_coordinatePermutation {d N : ℕ} (hd : 0 < d)
    (σ : Equiv.Perm (Fin d)) (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (s : WalkSteps d N) :
    walkPinningTwoStepTiltDensity hd t ht0 htd (coordinatePermutedWalk σ s) =
      walkPinningTwoStepTiltDensity hd t ht0 htd s := by
  unfold walkPinningTwoStepTiltDensity
  exact Finset.prod_congr rfl (fun k _ => twoStepTiltPairFactor_coordinatePermutation σ t _ _)

theorem simpleWalkTransitionProbability_coordinatePermutation {d : ℕ} (hd : 0 < d)
    (σ : Equiv.Perm (Fin d)) (n : ℕ) (x : LatticeSite d) :
    simpleWalkTransitionProbability hd n (coordinatePermutedSite σ x) =
      simpleWalkTransitionProbability hd n x := by
  unfold simpleWalkTransitionProbability
  congr 1
  rw [← (coordinatePermutedWalk (N := n) σ).sum_comp]
  simp only [walkPositionAt_coordinatePermutedWalk,
    (coordinatePermutedSite_injective σ).eq_iff]

theorem twoStepTiltPairFactor_negate {d : ℕ} (t : ℝ) (a b : Fin d × Bool) :
    walkPinningTwoStepTiltPairFactor t (a.1, !a.2) (b.1, !b.2) =
      walkPinningTwoStepTiltPairFactor t a b := by
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  cases a <;> cases b <;>
    simp only [walkPinningTwoStepTiltPairFactor, Bool.not_false, Bool.not_true,
      Prod.mk.injEq, and_true, and_false, Bool.true_eq_false,
      ite_false, Bool.false_eq_true]

theorem twoStepTiltDensity_negate {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (s : WalkSteps d N) :
    walkPinningTwoStepTiltDensity hd t ht0 htd (negateWalk s) =
      walkPinningTwoStepTiltDensity hd t ht0 htd s := by
  unfold walkPinningTwoStepTiltDensity
  exact Finset.prod_congr rfl (fun k _ => twoStepTiltPairFactor_negate t _ _)

theorem simpleWalkTransitionProbability_neg {d : ℕ} (hd : 0 < d)
    (n : ℕ) (x : LatticeSite d) :
    simpleWalkTransitionProbability hd n (-x) = simpleWalkTransitionProbability hd n x := by
  unfold simpleWalkTransitionProbability
  congr 1
  rw [← (negateWalk (d := d) (N := n)).sum_comp]
  simp only [negateWalk_endpoint, neg_inj]

theorem coordinatePermutedWalk_cons {d n : ℕ} (σ : Equiv.Perm (Fin d))
    (a : Fin d × Bool) (b : WalkSteps d n) :
    coordinatePermutedWalk σ (Fin.cons a b) =
      Fin.cons (σ a.1, a.2) (coordinatePermutedWalk σ b) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  · rfl

theorem negateWalk_cons {d n : ℕ} (a : Fin d × Bool) (b : WalkSteps d n) :
    negateWalk (Fin.cons a b) = Fin.cons (a.1, !a.2) (negateWalk b) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  · rfl

/-- A finite implementation average retaining the step before an odd cut. -/
@[expose] noncomputable def twoStepTiltSuffixTransitionAverage {d n : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (a : Fin d × Bool) : ℝ :=
  (∑ b : WalkSteps d n,
    walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.cons a b) *
      simpleWalkTransitionProbability hd n (walkPositionAt hd b n le_rfl)) /
        (2 * (d : ℝ)) ^ n

theorem twoStepTiltSuffixTransitionAverage_coordinatePermutation {d n : ℕ}
    (hd : 0 < d) (σ : Equiv.Perm (Fin d))
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (a : Fin d × Bool) :
    twoStepTiltSuffixTransitionAverage (n := n) hd t ht0 htd (σ a.1, a.2) =
      twoStepTiltSuffixTransitionAverage (n := n) hd t ht0 htd a := by
  unfold twoStepTiltSuffixTransitionAverage
  congr 1
  rw [← (coordinatePermutedWalk (N := n) σ).sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  rw [← coordinatePermutedWalk_cons, twoStepTiltDensity_coordinatePermutation,
    walkPositionAt_coordinatePermutedWalk, simpleWalkTransitionProbability_coordinatePermutation]

theorem twoStepTiltSuffixTransitionAverage_negate {d n : ℕ}
    (hd : 0 < d) (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (a : Fin d × Bool) :
    twoStepTiltSuffixTransitionAverage (n := n) hd t ht0 htd (a.1, !a.2) =
      twoStepTiltSuffixTransitionAverage (n := n) hd t ht0 htd a := by
  unfold twoStepTiltSuffixTransitionAverage
  congr 1
  rw [← (negateWalk (d := d) (N := n)).sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  rw [← negateWalk_cons, twoStepTiltDensity_negate, negateWalk_endpoint,
    simpleWalkTransitionProbability_neg]

theorem twoStepTiltSuffixTransitionAverage_canonical {d n : ℕ}
    (hd : 0 < d) (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (a : Fin d × Bool) :
    twoStepTiltSuffixTransitionAverage (n := n) hd t ht0 htd a =
      twoStepTiltSuffixTransitionAverage (n := n) hd t ht0 htd ((⟨0, hd⟩ : Fin d), true) := by
  let σ : Equiv.Perm (Fin d) := Equiv.swap a.1 ⟨0, hd⟩
  have hi : σ a.1 = ⟨0, hd⟩ := Equiv.swap_apply_left _ _
  have hp := twoStepTiltSuffixTransitionAverage_coordinatePermutation (n := n) hd σ t ht0 htd a
  rw [hi] at hp
  cases ha : a.2
  · rw [ha] at hp
    have hn := twoStepTiltSuffixTransitionAverage_negate (n := n) hd t ht0 htd
      ((⟨0, hd⟩ : Fin d), false)
    exact hp.symm.trans hn.symm
  · rw [ha] at hp
    exact hp.symm

end
end LeanPractice.PathOverlap.Internal
