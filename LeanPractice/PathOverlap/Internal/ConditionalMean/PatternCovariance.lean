module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.MixedCovariance
import Mathlib.Tactic

/-!
# Off-diagonal covariance under the actual marked walk law

Each selected positive physical gap contributes its exact covariance. Free
prefix/suffix steps and steps in distinct selected gaps have zero covariance.
The expression is a finite sum over the original physical marked-time carrier.
-/

open scoped BigOperators Classical
open LeanPractice.PathOverlap.Providers
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- Exact finite covariance decomposition for every selected meeting pattern. -/
theorem tilted_expectation_step_dot_eq_marked_sum {N : ℕ}
    (a : Fin (N + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (i j : Fin N) (hij : i ≠ j) :
    walkPinningTiltedExpectation (by decide : 0 < 3) a A hA
        (fun s => realStepDot (s i) (s j)) =
      ∑ k ∈ A,
        if ((max a.val (walkPinningPreviousMarkedTime A k).val ≤ i.val ∧ i.val < k.val) ∧
            (max a.val (walkPinningPreviousMarkedTime A k).val ≤ j.val ∧ j.val < k.val)) then
          -1 / ((((k.val - max a.val (walkPinningPreviousMarkedTime A k).val) +
              (k.val - max a.val (walkPinningPreviousMarkedTime A k).val) : ℕ) : ℝ) - 1)
        else 0 := by
  let C (m k : ℕ) : ℝ :=
    if (m ≤ i.val ∧ i.val < k) ∧ (m ≤ j.val ∧ j.val < k) then
      -1 / ((((k - m) + (k - m) : ℕ) : ℝ) - 1) else 0
  change walkPinningTiltedExpectation (by decide : 0 < 3) a A hA
    (fun s => realStepDot (s i) (s j)) =
      ∑ k ∈ A, C (max a.val (walkPinningPreviousMarkedTime A k).val) k.val
  revert hA
  induction A using Finset.induction_on_max with
  | empty =>
    intro hA
    rw [Finset.sum_empty]
    unfold walkPinningTiltedExpectation walkPinningTiltedWalkMass
    dsimp only
    simp only [Finset.prod_empty, one_div_mul_eq_div, ← Finset.sum_div,
      sum_walk_step_dot_eq_zero i j hij, zero_div]
  | insert k A hmax ih =>
    intro hA
    let m := max a (walkPinningPreviousMarkedTime A k)
    let hA' : ∀ l ∈ A, a.val < l.val := fun l hl => hA l (Finset.mem_insert_of_mem hl)
    let hk : ∀ l ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), m.val < l.val := by
      intro l hl
      have he := Finset.mem_singleton.mp hl
      subst l
      exact max_lt (hA k (Finset.mem_insert_self _ _)) (walkPinningPreviousMarkedTime_lt A k)
    have hkn : k ∉ A := fun hk => (lt_irrefl k.val) (hmax k hk)
    have hsum : (∑ l ∈ insert k A,
        C (max a.val (walkPinningPreviousMarkedTime (insert k A) l).val) l.val) =
        C m.val k.val + ∑ l ∈ A, C (max a.val (walkPinningPreviousMarkedTime A l).val) l.val := by
      rw [Finset.sum_insert hkn, walkPinningPreviousMarkedTime_insert_of_le A k k le_rfl]
      apply congrArg₂ (fun x y : ℝ => x + y) rfl
      apply Finset.sum_congr rfl
      intro l hl
      rw [walkPinningPreviousMarkedTime_insert_of_le A k l (hmax l hl).le]
    have hnew : walkPinningTiltedExpectation (by decide : 0 < 3) m {k} hk
        (fun s => realStepDot (s i) (s j)) = C m.val k.val :=
      tilted_expectation_singleton_dot (by decide) m k hk i j hij
    have hstep := tilted_expectation_insert_step_dot a A k hmax hA i j
    change walkPinningTiltedExpectation (by decide : 0 < 3) a (insert k A) hA
        (fun s => realStepDot (s i) (s j)) =
      (if i.val < m.val ∧ j.val < m.val then
        walkPinningTiltedExpectation (by decide : 0 < 3) a A hA'
          (fun s => realStepDot (s i) (s j)) else 0) +
      (if ¬ i.val < m.val ∧ ¬ j.val < m.val then
        walkPinningTiltedExpectation (by decide : 0 < 3) m {k} hk
          (fun s => realStepDot (s i) (s j)) else 0) at hstep
    have hlm (l : ↥(Finset.Icc (1 : ℕ) N)) (hl : l ∈ A) : l.val ≤ m.val := by
      have hp : l.val ≤ (walkPinningPreviousMarkedTime A k).val := by
        change l.val ≤ (A.filter (fun t => t.val < k.val)).sup (fun t => t.val)
        exact Finset.le_sup (s := A.filter (fun t => t.val < k.val)) (f := fun t => t.val)
          (Finset.mem_filter.mpr ⟨hl, hmax l hl⟩)
      change l.val ≤ max a.val (walkPinningPreviousMarkedTime A k).val
      exact hp.trans (Nat.le_max_right _ _)
    have holdzero (hfree : ¬ i.val < m.val ∨ ¬ j.val < m.val) :
        (∑ l ∈ A, C (max a.val (walkPinningPreviousMarkedTime A l).val) l.val) = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      dsimp only [C]
      apply ite_eq_right
      intro h
      rcases hfree with hi | hj
      · exact hi (h.1.2.trans_le (hlm l hl))
      · exact hj (h.2.2.trans_le (hlm l hl))
    have hnewzero (hfree : i.val < m.val ∨ j.val < m.val) : C m.val k.val = 0 := by
      dsimp only [C]
      apply ite_eq_right
      intro h
      rcases hfree with hi | hj
      · exact (not_le_of_gt hi) h.1.1
      · exact (not_le_of_gt hj) h.2.1
    rw [hsum, hstep, ih hA', hnew]
    by_cases hi : i.val < m.val <;> by_cases hj : j.val < m.val
    · rw [hnewzero (Or.inl hi)]
      simp only [hi, hj, and_self, ite_true, not_true_eq_false, ite_false, add_zero, zero_add]
    · rw [hnewzero (Or.inl hi), holdzero (Or.inr hj)]
      simp only [hi, hj, and_false, false_and, ite_false, not_true_eq_false, add_zero]
    · rw [hnewzero (Or.inr hj), holdzero (Or.inl hi)]
      simp only [hi, hj, and_false, false_and, ite_false, not_true_eq_false, add_zero]
    · rw [holdzero (Or.inl hi)]
      simp only [hi, hj, and_self, ite_false, not_false_eq_true, ite_true, zero_add, add_zero]

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
