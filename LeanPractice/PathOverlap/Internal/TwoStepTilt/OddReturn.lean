module

public import LeanPractice.PathOverlap.Internal.TwoStepTilt.Symmetry
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal
public section

private theorem stepDisplacement_injective {d : ℕ} :
    Function.Injective (stepDisplacement (d := d)) := by
  intro a b hab
  have hi : a.1 = b.1 := by
    by_contra h
    have he := congrFun hab a.1
    cases ha : a.2 <;> cases hb : b.2 <;>
      simp [stepDisplacement, h, ha, hb] at he
  apply Prod.ext hi
  have he := congrFun hab a.1
  cases ha : a.2 <;> cases hb : b.2 <;>
    simp_all [stepDisplacement]

private theorem position_cons_one {d n : ℕ} (hd : 0 < d)
    (a : Fin d × Bool) (b : WalkSteps d n) :
    walkPositionAt hd (Fin.cons a b) 1 (by omega) = stepDisplacement a := by
  funext i
  unfold walkPositionAt
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp only [Fin.cons_zero, Fin.val_zero, Nat.zero_lt_one, true_and,
      stepDisplacement, Pi.single_apply]
    by_cases h : a.1 = i
    · simp only [h, ite_true]
    · simp only [h, Ne.symm h, ite_false]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp only [show ¬j.val < 1 by omega, false_and, ite_false]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem position_cons_endpoint {d n : ℕ} (hd : 0 < d)
    (a : Fin d × Bool) (b : WalkSteps d n) :
    walkPositionAt hd (Fin.cons a b) (n + 1) le_rfl =
      stepDisplacement a + walkPositionAt hd b n le_rfl := by
  rw [walkPositionAt_endpoint_sum, Fin.sum_univ_succ, walkPositionAt_endpoint_sum]
  rfl

private theorem expectation_first_step {d n : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (a : Fin d × Bool) (F : WalkSteps d n → ℝ) :
    walkPinningTwoStepTiltExpectation hd t ht0 htd
      (fun s : WalkSteps d (n + 1) => if s 0 = a then F (fun j => s j.succ) else 0) =
      (∑ b : WalkSteps d n,
        walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.cons a b) * F b) /
          (2 * (d : ℝ)) ^ (n + 1) := by
  unfold walkPinningTwoStepTiltExpectation
  congr 1
  let e : (Fin d × Bool) × WalkSteps d n ≃ WalkSteps d (n + 1) :=
    Fin.consEquiv (fun _ => Fin d × Bool)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  change (∑ c : Fin d × Bool, ∑ b : WalkSteps d n,
    walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.cons c b) *
      (if c = a then F b else 0)) = _
  rw [Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl
    intro b _
    rw [ite_eq_left rfl]
  · intro c _ hca
    simp only [hca, ite_false, mul_zero, Finset.sum_const_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Identification of the frozen conditional quotient; the actual proved prefix
consistency theorem supplies the displayed implementation parameter at use. -/
theorem twoStepTiltOddStartReturnProbability_eq_suffix_of_prefix {d : ℕ}
    (hd : 0 < d) (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (hprefix : ∀ {M N : ℕ} (hMN : M ≤ N) (F : WalkSteps d M → ℝ),
      walkPinningTwoStepTiltExpectation hd t ht0 htd
        (fun s : WalkSteps d N => F (fun j => s (Fin.castLE hMN j))) =
      walkPinningTwoStepTiltExpectation hd t ht0 htd F)
    (n : ℕ) :
    walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd n =
      twoStepTiltSuffixTransitionAverage (n := n) hd t ht0 htd
        ((⟨0, hd⟩ : Fin d), true) := by
  let a : Fin d × Bool := ((⟨0, hd⟩ : Fin d), true)
  let u : LatticeSite d := fun i => if i = (⟨0, hd⟩ : Fin d) then (1 : ℤ) else 0
  have hua : stepDisplacement a = u := by
    funext i
    simp only [a, u, stepDisplacement, Pi.single_apply, ite_true]
  have hevent {m : ℕ} (s : WalkSteps d (m + 1)) :
      walkPositionAt hd s 1 (by omega) = u ↔ s 0 = a := by
    have hs : Fin.cons (s 0) (fun j : Fin m => s j.succ) = s := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> rfl
    rw [← hs, position_cons_one, ← hua]
    exact stepDisplacement_injective.eq_iff
  have hnum :
      walkPinningTwoStepTiltExpectation hd t ht0 htd
        (fun s : WalkSteps d (n + 1) => if walkPositionAt hd s 1 (by omega) = u then
          simpleWalkTransitionProbability hd n
            (walkPositionAt hd s (n + 1) le_rfl - walkPositionAt hd s 1 (by omega)) else 0) =
      (∑ b : WalkSteps d n,
        walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.cons a b) *
          simpleWalkTransitionProbability hd n (walkPositionAt hd b n le_rfl)) /
            (2 * (d : ℝ)) ^ (n + 1) := by
    rw [← expectation_first_step hd t ht0 htd a
      (fun b => simpleWalkTransitionProbability hd n (walkPositionAt hd b n le_rfl))]
    congr 1
    funext s
    simp only [hevent]
    split_ifs with hs
    · congr 1
      have hcons : Fin.cons a (fun j : Fin n => s j.succ) = s := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j
        · exact hs.symm
        · rfl
      rw [← hcons, position_cons_endpoint, position_cons_one, add_sub_cancel_left]
      rfl
    · rfl
  have hden :
      walkPinningTwoStepTiltExpectation hd t ht0 htd
        (fun s : WalkSteps d (n + 1) => if walkPositionAt hd s 1 (by omega) = u then (1 : ℝ) else 0) =
      1 / (2 * (d : ℝ)) := by
    have hp := hprefix (M := 1) (N := n + 1) (by omega)
      (fun s : WalkSteps d 1 => if s 0 = a then (1 : ℝ) else 0)
    have he :
        (fun s : WalkSteps d (n + 1) => if walkPositionAt hd s 1 (by omega) = u then (1 : ℝ) else 0) =
        (fun s : WalkSteps d (n + 1) => if s 0 = a then (1 : ℝ) else 0) := by
      funext s
      simp only [hevent]
    rw [he]
    change walkPinningTwoStepTiltExpectation hd t ht0 htd
      (fun s : WalkSteps d (n + 1) => if s 0 = a then (1 : ℝ) else 0) = _
    rw [show (fun s : WalkSteps d (n + 1) => if s 0 = a then (1 : ℝ) else 0) =
        (fun s : WalkSteps d (n + 1) =>
          (fun v : WalkSteps d 1 => if v 0 = a then (1 : ℝ) else 0)
            (fun j => s (Fin.castLE (show 1 ≤ n + 1 by omega) j))) by rfl,
      hp]
    have hfirst := expectation_first_step (n := 0) hd t ht0 htd a (fun _ => (1 : ℝ))
    simpa [walkPinningTwoStepTiltDensity] using hfirst
  change _ / _ = _
  rw [hnum, hden]
  unfold twoStepTiltSuffixTransitionAverage
  rw [pow_succ]
  have hD : (2 * (d : ℝ)) ≠ 0 := by positivity
  field_simp
  rfl

end
end LeanPractice.PathOverlap.Internal
