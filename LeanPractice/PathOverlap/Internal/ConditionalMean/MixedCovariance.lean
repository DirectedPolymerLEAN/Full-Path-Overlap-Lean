module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.SingletonCovariance
import Mathlib.Tactic

/-! Covariance of complementary independent coordinate families. -/

open scoped BigOperators Classical
open LeanPractice.PathOverlap.Providers
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- Centering removes both cross-part contributions to an inner-product mean. -/
theorem independent_mixed_dot_eq {Ω Ψ ι : Type*}
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (R : (Ψ → ℝ) →ₗ[ℝ] ℝ)
    (hL : L (fun _ => 1) = 1) (hR : R (fun _ => 1) = 1)
    (X : Ω → ι → Fin 3 → ℝ) (Y : Ψ → ι → Fin 3 → ℝ)
    (hY : ∀ i c, R (fun y => Y y i c) = 0)
    (P : ι → Prop) [DecidablePred P] (i j : ι) :
    L (fun x => R (fun y => ∑ c : Fin 3,
      (if P i then X x i c else Y y i c) * (if P j then X x j c else Y y j c))) =
      (if P i ∧ P j then L (fun x => ∑ c : Fin 3, X x i c * X x j c) else 0) +
      (if ¬ P i ∧ ¬ P j then R (fun y => ∑ c : Fin 3, Y y i c * Y y j c) else 0) := by
  by_cases hi : P i <;> by_cases hj : P j
  · simp only [hi, hj, ite_true, not_true_eq_false, and_self, ite_false, add_zero,
      linear_expectation_const R hR]
  · simp only [hi, hj, ite_true, ite_false, not_true_eq_false, false_and, and_false,
      zero_add]
    simp_rw [linear_expectation_sum, linear_expectation_const_mul, hY, mul_zero]
    simp only [linear_expectation_const L hL, Finset.sum_const_zero]
  · simp only [hi, hj, ite_true, ite_false, not_true_eq_false, false_and, and_false,
      add_zero]
    simp_rw [linear_expectation_sum, linear_expectation_mul_const, hY, zero_mul]
    simp only [linear_expectation_const L hL, Finset.sum_const_zero]
  · simp only [hi, hj, ite_true, ite_false, not_false_eq_true, and_self, zero_add,
      linear_expectation_const L hL]

/-- Inserting the last selected meeting preserves the old prefix covariance and
replaces the complementary covariance by that of the new interval. -/
theorem tilted_expectation_insert_step_dot {N : ℕ}
    (a : Fin (N + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (k : ↥(Finset.Icc (1 : ℕ) N)) (hmax : ∀ j ∈ A, j.val < k.val)
    (hA : ∀ j ∈ insert k A, a.val < j.val) (i j : Fin N) :
    let m := max a (walkPinningPreviousMarkedTime A k)
    let hA' : ∀ j ∈ A, a.val < j.val := fun j hj => hA j (Finset.mem_insert_of_mem hj)
    let hk : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), m.val < j.val := by
      intro j hj
      have hjk : j = k := Finset.mem_singleton.mp hj
      subst j
      exact max_lt (hA k (Finset.mem_insert_self k A)) (walkPinningPreviousMarkedTime_lt A k)
    walkPinningTiltedExpectation (by decide : 0 < 3) a (insert k A) hA
        (fun s => realStepDot (s i) (s j)) =
      (if i.val < m.val ∧ j.val < m.val then
        walkPinningTiltedExpectation (by decide : 0 < 3) a A hA'
          (fun s => realStepDot (s i) (s j)) else 0) +
      (if ¬ i.val < m.val ∧ ¬ j.val < m.val then
        walkPinningTiltedExpectation (by decide : 0 < 3) m {k} hk
          (fun s => realStepDot (s i) (s j)) else 0) := by
  dsimp only
  let m := max a (walkPinningPreviousMarkedTime A k)
  let hA' : ∀ j ∈ A, a.val < j.val := fun j hj => hA j (Finset.mem_insert_of_mem hj)
  let hk : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), m.val < j.val := by
    intro j hj
    have hjk : j = k := Finset.mem_singleton.mp hj
    subst j
    exact max_lt (hA k (Finset.mem_insert_self k A)) (walkPinningPreviousMarkedTime_lt A k)
  let L : (WalkSteps 3 N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := walkPinningTiltedExpectation (by decide : 0 < 3) a A hA'
      map_add' F G := tilted_expectation_add (by decide) a A hA' F G
      map_smul' c F := tilted_expectation_const_mul (by decide) a A hA' c F }
  let R : (WalkSteps 3 N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := walkPinningTiltedExpectation (by decide : 0 < 3) m {k} hk
      map_add' F G := tilted_expectation_add (by decide) m {k} hk F G
      map_smul' c F := tilted_expectation_const_mul (by decide) m {k} hk c F }
  let ξ (s : WalkSteps 3 N) (i : Fin N) (c : Fin 3) : ℝ := (stepDisplacement (s i) c : ℝ)
  let P : Fin N → Prop := fun i => i.val < m.val
  have hLn : L (fun _ => 1) = 1 := tilted_expectation_const (by decide) _ _ _ 1
  have hRn : R (fun _ => 1) = 1 := tilted_expectation_const (by decide) _ _ _ 1
  have hY := tilted_expectation_singleton_vector_moments m k hk
  have hcoord (s t : WalkSteps 3 N) (i : Fin N) (c : Fin 3) :
      (stepDisplacement ((fun j => if P j then s j else t j) i) c : ℝ) =
        if P i then ξ s i c else ξ t i c := by
    dsimp only [ξ]
    split_ifs <;> rfl
  rw [tilted_expectation_insert_resampling (by decide : 0 < 3) a A k hmax hA]
  change L (fun s => R (fun t => realStepDot
    ((fun i => if P i then s i else t i) i)
    ((fun i => if P i then s i else t i) j))) = _
  simp_rw [realStepDot, hcoord]
  exact independent_mixed_dot_eq L R hLn hRn ξ ξ hY.1 P i j

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
