module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.SingletonMean
import Mathlib.Tactic

/-!
# Covariance at one selected meeting

Step slot i is the increment from physical time i to i+1. Thus the selected
physical interval (a,k] uses precisely slots a <= i < k. The model's approved
physical-time definitions are unchanged.
-/

open scoped BigOperators Classical
open LeanPractice.PathOverlap.Providers
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- Flipping a step outside the selected interval leaves its tilted mass fixed. -/
theorem tilted_mass_singleton_flip_free {d N : ℕ} (hd : 0 < d)
    (a : Fin (N + 1)) (k : ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), a.val < j.val)
    (i : Fin N) (hfree : ¬ (a.val ≤ i.val ∧ i.val < k.val)) (s : WalkSteps d N) :
    walkPinningTiltedWalkMass hd a {k} hA (flipStepCoordinate i s) =
      walkPinningTiltedWalkMass hd a {k} hA s := by
  rw [tilted_mass_singleton, tilted_mass_singleton]
  have hak : a.val ≤ k.val := (hA k (Finset.mem_singleton_self _)).le
  have hkN : k.val ≤ N := (Finset.mem_Icc.mp k.property).2
  have hinc :
      walkPositionAt hd (flipStepCoordinate i s) k.val hkN -
          walkPositionAt hd (flipStepCoordinate i s) a.val (Nat.le_of_lt_succ a.isLt) =
        walkPositionAt hd s k.val hkN -
          walkPositionAt hd s a.val (Nat.le_of_lt_succ a.isLt) := by
    rw [walk_position_at_increment_sum hd (flipStepCoordinate i s) a.val k.val hak hkN,
      walk_position_at_increment_sum hd s a.val k.val hak hkN]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : a.val ≤ j.val ∧ j.val < k.val
    · have hji : j ≠ i := by
        intro he
        subst j
        exact hfree hj
      rw [ite_eq_left hj, ite_eq_left hj, flipStepCoordinate_ne i s hji]
    · rw [ite_eq_right hj, ite_eq_right hj]
  rw [hinc]

/-- A free step has zero covariance with every distinct step under the actual
one-meeting law, including a step inside the selected interval. -/
theorem tilted_expectation_singleton_dot_free {d N : ℕ} (hd : 0 < d)
    (a : Fin (N + 1)) (k : ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), a.val < j.val)
    (i j : Fin N) (hij : i ≠ j) (hfree : ¬ (a.val ≤ i.val ∧ i.val < k.val)) :
    walkPinningTiltedExpectation hd a {k} hA (fun s => realStepDot (s i) (s j)) = 0 := by
  let F : WalkSteps d N → ℝ := fun s =>
    walkPinningTiltedWalkMass hd a {k} hA s * realStepDot (s i) (s j)
  have he := Equiv.sum_comp (flipStepCoordinate (d := d) i) F
  have hpoint (s : WalkSteps d N) : F (flipStepCoordinate i s) = -F s := by
    dsimp only [F]
    rw [tilted_mass_singleton_flip_free hd a k hA i hfree s,
      flipStepCoordinate_self, flipStepCoordinate_ne i s hij.symm, realStepDot_bool_not_left]
    ring
  simp_rw [hpoint] at he
  rw [Finset.sum_neg_distrib] at he
  change (∑ s, F s) = 0
  linarith only [he]

/-- The exact off-diagonal covariance for two steps in the selected physical interval. -/
theorem tilted_expectation_singleton_dot_inside {d N : ℕ} (hd : 0 < d)
    (a : Fin (N + 1)) (k : ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), a.val < j.val)
    (i j : Fin N) (hij : i ≠ j)
    (hi : a.val ≤ i.val ∧ i.val < k.val) (hj : a.val ≤ j.val ∧ j.val < k.val) :
    walkPinningTiltedExpectation hd a {k} hA (fun s => realStepDot (s i) (s j)) =
      -1 / ((((k.val - a.val) + (k.val - a.val) : ℕ) : ℝ) - 1) := by
  rcases a with ⟨a, ha⟩
  rcases k with ⟨k, hk⟩
  have hak : a < k := hA ⟨k, hk⟩ (Finset.mem_singleton_self _)
  have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
  obtain ⟨r, hkr⟩ := Nat.exists_eq_add_of_le hak.le
  obtain ⟨t, hNt⟩ := Nat.exists_eq_add_of_le hkN
  have hN : N = a + (r + t) := by omega
  clear hNt
  subst N
  subst k
  have hr : 0 < r := by omega
  change a ≤ i.val ∧ i.val < a + r at hi
  change a ≤ j.val ∧ j.val < a + r at hj
  let ii : Fin r := ⟨i.val - a, by omega⟩
  let jj : Fin r := ⟨j.val - a, by omega⟩
  have hi' : Fin.natAdd a (Fin.castAdd t ii) = i := by
    apply Fin.ext
    simp only [Fin.val_natAdd, Fin.val_castAdd, ii]
    omega
  have hj' : Fin.natAdd a (Fin.castAdd t jj) = j := by
    apply Fin.ext
    simp only [Fin.val_natAdd, Fin.val_castAdd, jj]
    omega
  have hij' : ii ≠ jj := by
    intro he
    apply hij
    rw [← hi', ← hj', he]
  have hlocal := tilted_expectation_local_interval hd a r t hr
    (fun s => realStepDot (s ii) (s jj))
  dsimp only at hlocal
  simp only [hi', hj'] at hlocal
  rw [hlocal]
  simpa only [Nat.add_sub_cancel_left] using
    tilted_expectation_one_interval_step_dot hd hr ii jj hij'

/-- Off-diagonal covariance vanishes outside the selected interval and has the
exact returning-walk value inside; no first-return event is imposed. -/
theorem tilted_expectation_singleton_dot {d N : ℕ} (hd : 0 < d)
    (a : Fin (N + 1)) (k : ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), a.val < j.val)
    (i j : Fin N) (hij : i ≠ j) :
    walkPinningTiltedExpectation hd a {k} hA (fun s => realStepDot (s i) (s j)) =
      if (a.val ≤ i.val ∧ i.val < k.val) ∧ (a.val ≤ j.val ∧ j.val < k.val) then
        -1 / ((((k.val - a.val) + (k.val - a.val) : ℕ) : ℝ) - 1) else 0 := by
  by_cases hi : a.val ≤ i.val ∧ i.val < k.val
  · by_cases hj : a.val ≤ j.val ∧ j.val < k.val
    · rw [ite_eq_left ⟨hi, hj⟩]
      exact tilted_expectation_singleton_dot_inside hd a k hA i j hij hi hj
    · rw [ite_eq_right (fun h => hj h.2)]
      have hsymm : (fun s : WalkSteps d N => realStepDot (s i) (s j)) =
          fun s => realStepDot (s j) (s i) := by
        funext s
        exact realStepDot_comm _ _
      rw [hsymm]
      exact tilted_expectation_singleton_dot_free hd a k hA j i hij.symm hj
  · rw [ite_eq_right (fun h => hi h.1)]
    exact tilted_expectation_singleton_dot_free hd a k hA i j hij hi

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
