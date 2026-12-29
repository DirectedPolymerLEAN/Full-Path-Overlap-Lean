module

public import Drafts.PathOverlap.Providers.WalkPinningConditionalVarianceBound
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
open LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal
public section

/-- The mean of a quadratic form on independently resampled centered vectors
splits into its two within-part means. -/
theorem independent_mixed_quadratic_mean_eq {Ω Ψ ι : Type*} [Fintype ι]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (R : (Ψ → ℝ) →ₗ[ℝ] ℝ)
    (hL : L (fun _ => 1) = 1) (hR : R (fun _ => 1) = 1)
    (X : Ω → ι → Fin 3 → ℝ) (Y : Ψ → ι → Fin 3 → ℝ)
    (hY : ∀ i c, R (fun y => Y y i c) = 0)
    (P : ι → Prop) [DecidablePred P] (M : ι → ι → ℝ) :
    L (fun x => R (fun y => ∑ p : ι × ι, M p.1 p.2 * ∑ c : Fin 3,
        (if P p.1 then X x p.1 c else Y y p.1 c) *
          (if P p.2 then X x p.2 c else Y y p.2 c))) =
      L (fun x => ∑ p : ι × ι, (if P p.1 ∧ P p.2 then M p.1 p.2 else 0) *
        ∑ c : Fin 3, X x p.1 c * X x p.2 c) +
      R (fun y => ∑ p : ι × ι, (if ¬ P p.1 ∧ ¬ P p.2 then M p.1 p.2 else 0) *
        ∑ c : Fin 3, Y y p.1 c * Y y p.2 c) := by
  have hpoint (i j : ι) (c : Fin 3) :
      L (fun x => R (fun y =>
          (if P i then X x i c else Y y i c) * (if P j then X x j c else Y y j c))) =
        (if P i ∧ P j then L (fun x => X x i c * X x j c) else 0) +
        (if ¬ P i ∧ ¬ P j then R (fun y => Y y i c * Y y j c) else 0) := by
    by_cases hi : P i <;> by_cases hj : P j
    · simp only [hi,hj,ite_true,not_true_eq_false,and_self,ite_false,add_zero,
        linear_expectation_const R hR]
    · simp only [hi,hj,ite_true,ite_false,not_true_eq_false,false_and,and_false,
        zero_add,linear_expectation_const_mul,hY,mul_zero,linear_expectation_const L hL]
    · simp only [hi,hj,ite_true,ite_false,not_true_eq_false,false_and,and_false,
        add_zero,linear_expectation_mul_const,hY,zero_mul,linear_expectation_const L hL]
    · simp only [hi,hj,ite_true,ite_false,not_false_eq_true,and_self,
        zero_add,linear_expectation_const L hL]
  simp_rw [linear_expectation_sum,linear_expectation_const_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [linear_expectation_sum]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [hpoint,mul_add]
  by_cases hi : P p.1 <;> by_cases hj : P p.2 <;> simp only [hi,hj,ite_true,
    ite_false,not_true_eq_false,not_false_eq_true,and_self,false_and,and_false,mul_zero,zero_mul]

/-- Inserting the last marked interval splits the actual quadratic mean
into the previously marked prefix and the new interval law. -/
theorem tilted_expectation_insert_quadratic_mean {N : ℕ}
    (a : Fin (N + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (k : ↥(Finset.Icc (1 : ℕ) N)) (hmax : ∀ j ∈ A, j.val < k.val)
    (hA : ∀ j ∈ insert k A, a.val < j.val) (M : Fin N → Fin N → ℝ) :
    let m := max a (walkPinningPreviousMarkedTime A k)
    let hA' : ∀ j ∈ A, a.val < j.val := fun j hj => hA j (Finset.mem_insert_of_mem hj)
    let hk : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), m.val < j.val := by
      intro j hj
      have hjk : j = k := Finset.mem_singleton.mp hj
      subst j
      exact max_lt (hA k (Finset.mem_insert_self k A)) (walkPinningPreviousMarkedTime_lt A k)
    walkPinningTiltedExpectation (by decide : 0 < 3) a (insert k A) hA
        (fun s => ∑ p : Fin N × Fin N, M p.1 p.2 * realStepDot (s p.1) (s p.2)) =
      walkPinningTiltedExpectation (by decide : 0 < 3) a A hA'
        (fun s => ∑ p : Fin N × Fin N,
          (if p.1.val < m.val ∧ p.2.val < m.val then M p.1 p.2 else 0) *
            realStepDot (s p.1) (s p.2)) +
      walkPinningTiltedExpectation (by decide : 0 < 3) m {k} hk
        (fun s => ∑ p : Fin N × Fin N,
          (if ¬ p.1.val < m.val ∧ ¬ p.2.val < m.val then M p.1 p.2 else 0) *
            realStepDot (s p.1) (s p.2)) := by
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
  change L (fun s => R (fun t => ∑ p : Fin N × Fin N, M p.1 p.2 *
      realStepDot ((fun i => if P i then s i else t i) p.1)
        ((fun i => if P i then s i else t i) p.2))) = _
  simp_rw [realStepDot,hcoord]
  exact independent_mixed_quadratic_mean_eq L R hLn hRn ξ ξ hY.1 P M

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
