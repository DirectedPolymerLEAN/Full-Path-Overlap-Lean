module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.IntervalMean
public import LeanPractice.PathOverlap.Internal.ConditionalMean.MixedMean
import Mathlib.Tactic

/-! Restriction of the actual one-meeting law to its selected physical interval. -/

open scoped BigOperators Classical
open LeanPractice.PathOverlap.Providers
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- The ordinary uniform walk has zero off-diagonal step covariance. -/
theorem sum_walk_step_dot_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (i j : ι) (hij : i ≠ j) :
    (∑ s : ι → Fin d × Bool, realStepDot (s i) (s j)) = 0 := by
  let F : (ι → Fin d × Bool) → ℝ := fun s => realStepDot (s i) (s j)
  have he := Equiv.sum_comp (flipStepCoordinate (d := d) i) F
  have hpoint (s : ι → Fin d × Bool) : F (flipStepCoordinate i s) = -F s := by
    dsimp only [F]
    rw [flipStepCoordinate_self, flipStepCoordinate_ne i s hij.symm,
      realStepDot_bool_not_left]
  simp_rw [hpoint] at he
  rw [Finset.sum_neg_distrib] at he
  change (∑ s, F s) = 0
  linarith only [he]

/-- An observable using only the selected interval has exactly its short
one-interval tilted expectation; both surrounding free pieces are summed out. -/
theorem tilted_expectation_local_interval {d : ℕ} (hd : 0 < d)
    (a r t : ℕ) (hr : 0 < r) (F : WalkSteps d r → ℝ) :
    let N := a + (r + t)
    let k : ↥(Finset.Icc (1 : ℕ) N) := ⟨a + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let base : Fin (N + 1) := ⟨a, by omega⟩
    let hK : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), base.val < j.val := by
      intro j hj
      have he := Finset.mem_singleton.mp hj
      subst j
      exact Nat.lt_add_of_pos_right hr
    let l : ↥(Finset.Icc (1 : ℕ) r) := ⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩
    let hR : ∀ j ∈ ({l} : Finset ↥(Finset.Icc (1 : ℕ) r)), (0 : Fin (r + 1)).val < j.val := by
      intro j hj
      have he := Finset.mem_singleton.mp hj
      subst j
      exact hr
    walkPinningTiltedExpectation hd base {k} hK
        (fun s => F (fun i => s (Fin.natAdd a (Fin.castAdd t i)))) =
      walkPinningTiltedExpectation hd (0 : Fin (r + 1)) {l} hR F := by
  dsimp only
  rw [tilted_expectation_singleton_three_blocks hd a r t hr]
  simp only [Fin.append_right, Fin.append_left]
  have hden (n : ℕ) : (2 * (d : ℝ)) ^ n ≠ 0 := by
    apply pow_ne_zero
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hd.ne')
  have htail (v : WalkSteps d r) :
      (∑ _w : WalkSteps d t, F v) / (2 * (d : ℝ)) ^ t = F v := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, walk_steps_card_real]
    exact mul_div_cancel_left₀ (F v) (hden t)
  simp_rw [htail]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, walk_steps_card_real]
  exact mul_div_cancel_left₀ _ (hden a)

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
