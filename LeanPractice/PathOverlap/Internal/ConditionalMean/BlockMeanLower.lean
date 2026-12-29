module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.SingletonQuadraticLower
import Mathlib.Tactic

/-! The actual block quadratic mean controls the sum of positive-gap rewards. -/

open scoped BigOperators Classical
open LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- The existing physical-time quadratic form, reindexed by its step slots. -/
theorem block_quadratic_as_fin_steps {d : ℕ} (hd : 0 < d) (L : ℕ+)
    (s : WalkSteps d L.val) :
    walkPinningBlockQuadraticForm hd L s 1 (by simp) =
      -(∑ p : Fin L.val × Fin L.val,
        walkPinningChangeMatrixEntry L (timeIndexEquiv L.val p.1) (timeIndexEquiv L.val p.2) *
          realStepDot (s p.1) (s p.2)) := by
  rw [block_quadratic_first_as_steps]
  apply congrArg Neg.neg
  let e := timeIndexEquiv L.val
  have h := (e.prodCongr e).sum_comp
    (fun p : ↥(Finset.Icc (1 : ℕ) L.val) × ↥(Finset.Icc (1 : ℕ) L.val) =>
      walkPinningChangeMatrixEntry L p.1 p.2 * realStepDot (s (e.symm p.1)) (s (e.symm p.2)))
  simpa only [Equiv.prodCongr_apply, Prod.map, Equiv.symm_apply_apply] using h.symm

/-- One selected physical gap supplies its square-root reward to the full
block statistic; the surrounding free increments contribute no negative mean. -/
theorem tilted_singleton_block_mean_lower (L : ℕ+)
    (a : Fin (L.val + 1)) (k : ↥(Finset.Icc (1 : ℕ) L.val))
    (hA : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) L.val)), a.val < j.val) :
    (Real.sqrt ((L.val : ℝ) * Real.log (L.val : ℝ)))⁻¹ *
        (Real.sqrt ((k.val - a.val : ℕ) : ℝ) - 1) / 2 ≤
      walkPinningTiltedExpectation (by decide : 0 < 3) a {k} hA
        (fun s => walkPinningBlockQuadraticForm (by decide : 0 < 3) L s 1 (by simp)) := by
  let r : ℕ := k.val - a.val
  have hak : a.val < k.val := hA k (Finset.mem_singleton_self _)
  have hr : 0 < r := Nat.sub_pos_of_lt hak
  have hakL : a.val + r ≤ L.val := by
    have hk := (Finset.mem_Icc.mp k.property).2
    dsimp only [r]
    omega
  let e : Fin r → Fin L.val := fun i => ⟨a.val + i.val, by have := i.isLt; omega⟩
  have he : Function.Injective e := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change a.val + i.val = a.val + j.val at hv
    omega
  have hinside (i : Fin r) : a.val ≤ (e i).val ∧ (e i).val < k.val := by
    dsimp only [e]
    have := i.isLt
    dsimp only [r] at this
    omega
  let M : Fin L.val → Fin L.val → ℝ := fun i j =>
    walkPinningChangeMatrixEntry L (timeIndexEquiv L.val i) (timeIndexEquiv L.val j)
  have hlocal := tilted_expectation_physical_interval_quadratic_mean_lower
    (by decide : 0 < 3) hr L a.val hakL
  change (Real.sqrt ((L.val : ℝ) * Real.log (L.val : ℝ)))⁻¹ *
      (Real.sqrt (r : ℝ) - 1) / 2 ≤
    walkPinningTiltedExpectation (by decide : 0 < 3) (0 : Fin (r + 1))
      {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
      (fun j _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp j.property).1)
      (fun s => -(∑ p : Fin r × Fin r, M (e p.1) (e p.2) * realStepDot (s p.1) (s p.2))) at hlocal
  have hdom := singleton_quadratic_mean_ge_local (by decide : 0 < 3) hr a k hA rfl e he hinside
    M (fun i j => walkPinningChangeMatrixEntry_nonneg L _ _)
    (fun i => walkPinningChangeMatrixEntry_diag L _)
  have hF : (fun s : WalkSteps 3 L.val =>
      walkPinningBlockQuadraticForm (by decide : 0 < 3) L s 1 (by simp)) =
        fun s => -(∑ p : Fin L.val × Fin L.val, M p.1 p.2 * realStepDot (s p.1) (s p.2)) := by
    funext s
    exact block_quadratic_as_fin_steps (by decide) L s
  rw [hF]
  exact hlocal.trans hdom

/-- The deterministic lower estimate for the mean, on the exact approved
physical-time pattern carrier. The bound includes an empty selected pattern. -/
theorem tilted_block_mean_ge_gap_reward (L : ℕ+)
    (a : Fin (L.val + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) L.val))
    (hA : ∀ k ∈ A, a.val < k.val) :
    (Real.sqrt ((L.val : ℝ) * Real.log (L.val : ℝ)))⁻¹ *
        (∑ k ∈ A, (Real.sqrt ((k.val - max a.val (walkPinningPreviousMarkedTime A k).val : ℕ) : ℝ) - 1)) / 2 ≤
      walkPinningTiltedExpectation (by decide : 0 < 3) a A hA
        (fun s => walkPinningBlockQuadraticForm (by decide : 0 < 3) L s 1 (by simp)) := by
  let M : Fin L.val → Fin L.val → ℝ := fun i j =>
    walkPinningChangeMatrixEntry L (timeIndexEquiv L.val i) (timeIndexEquiv L.val j)
  have hdecomp := tilted_quadratic_mean_eq_sum_singletons a A hA M
    (fun i => walkPinningChangeMatrixEntry_diag L _)
  have hF : (fun s : WalkSteps 3 L.val =>
      walkPinningBlockQuadraticForm (by decide : 0 < 3) L s 1 (by simp)) =
        fun s => -(∑ p : Fin L.val × Fin L.val, M p.1 p.2 * realStepDot (s p.1) (s p.2)) := by
    funext s
    exact block_quadratic_as_fin_steps (by decide) L s
  let E (k : ↥A) := walkPinningTiltedExpectation (by decide : 0 < 3)
    (max a (walkPinningPreviousMarkedTime A k.val)) {k.val}
    (by
      intro l hl
      have he : l = k.val := Finset.mem_singleton.mp hl
      subst l
      exact max_lt (hA k.val k.property) (walkPinningPreviousMarkedTime_lt A k.val))
  let F : WalkSteps 3 L.val → ℝ := fun s =>
    walkPinningBlockQuadraticForm (by decide : 0 < 3) L s 1 (by simp)
  have heq : walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F =
      ∑ k : ↥A, E k F := by
    dsimp only [F]
    rw [hF]
    exact hdecomp
  change _ ≤ walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F
  rw [heq, ← Finset.sum_coe_sort A]
  let reward (k : ↥A) : ℝ :=
    Real.sqrt ((k.val.val - max a.val (walkPinningPreviousMarkedTime A k.val).val : ℕ) : ℝ) - 1
  let c := (Real.sqrt ((L.val : ℝ) * Real.log (L.val : ℝ)))⁻¹
  change c * (∑ k : ↥A, reward k) / 2 ≤ ∑ k : ↥A, E k F
  have hsum : c * (∑ k : ↥A, reward k) / 2 = ∑ k : ↥A, c * reward k / 2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [hsum]
  apply Finset.sum_le_sum
  intro k _
  have h := tilted_singleton_block_mean_lower L
    (max a (walkPinningPreviousMarkedTime A k.val)) k.val
    (by
      intro l hl
      have he : l = k.val := Finset.mem_singleton.mp hl
      subst l
      exact max_lt (hA k.val k.property) (walkPinningPreviousMarkedTime_lt A k.val))
  simpa only [Fin.val_max] using h

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
