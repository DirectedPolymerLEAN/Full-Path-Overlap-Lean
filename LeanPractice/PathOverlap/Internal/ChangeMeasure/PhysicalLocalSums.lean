module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.ShiftedSourceChains
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.SelectedPatternAveraging
import Mathlib.Tactic

/-! Exact finite conversion of all physical internal patterns to the existing
local conditional-pattern carriers. Incoming factors may be signed. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
public section

theorem physical_internal_sum_eq_local_pattern_sum {d m : ℕ} (hd : 0 < d)
    (L : ℕ+) (I : Finset ℕ+) (hI : ∀ j ∈ I, j.val ≤ m)
    (a b : I → Fin (L.val + 1)) (hab : ∀ j, a j ≤ b j)
    (s : WalkSteps d (m * L.val)) (w : ℕ → ℕ → ℝ)
    (hW : ∀ (i j : ℕ) (hij : i < j) (hjN : j ≤ m * L.val),
      w i j = simpleWalkTransitionProbability hd (j - i)
        (walkPositionAt hd s j hjN - walkPositionAt hd s i (hij.le.trans hjN)) /
          (walkCollisionGreenFunction hd).toReal) (c : I → ℝ) :
    let C := fun j : I => {A : Finset ↥(Finset.Icc (1 : ℕ) L.val) //
      (∀ k ∈ A, (a j).val < k.val ∧ k.val ≤ (b j).val) ∧
        max (a j).val (A.sup (fun k => k.val)) = (b j).val}
    let o := fun j : I => (j.val.val - 1) * L.val
    let B := fun j : I => (Finset.Ioo (o j + (a j).val) (o j + (b j).val)).powerset
    let T := fun (j : I) (A : C j) =>
      ∏ k ∈ A.val, simpleWalkTransitionProbability hd
        ((o j + k.val) - (o j + (max (a j) (walkPinningPreviousMarkedTime A.val k)).val))
        (walkPositionAt hd s (o j + k.val) (by
            have hb := block_end_le_of_label_le L j.val (hI j.val j.property)
            change o j + L.val ≤ m * L.val at hb
            have hk := (Finset.mem_Icc.mp k.property).2
            omega) -
          walkPositionAt hd s (o j + (max (a j) (walkPinningPreviousMarkedTime A.val k)).val)
            (by
              have hb := block_end_le_of_label_le L j.val (hI j.val j.property)
              change o j + L.val ≤ m * L.val at hb
              have hp := (max (a j) (walkPinningPreviousMarkedTime A.val k)).isLt
              omega)) / (walkCollisionGreenFunction hd).toReal
    (∑ U : (j : I) → ↥(B j), ∏ j : I, c j *
      (if o j + (a j).val = o j + (b j).val then 1 else
        finiteChainWeight w (o j + (a j).val) (insert (o j + (b j).val) (U j).val))) =
      (∏ j : I, c j) * ∑ A : (j : I) → C j, ∏ j : I, T j (A j) := by
  intro C o B T
  let U (j : I) (A : ↥(B j)) : ℝ :=
    if o j + (a j).val = o j + (b j).val then 1 else
      finiteChainWeight w (o j + (a j).val) (insert (o j + (b j).val) A.val)
  let F (j : I) (A : ↥(B j)) : ℝ := c j * U j A
  have hsum (j : I) : (∑ A : ↥(B j), U j A) = ∑ A : C j, T j A := by
    calc
      _ = ∑ A ∈ B j, if o j + (a j).val = o j + (b j).val then 1 else
          finiteChainWeight w (o j + (a j).val) (insert (o j + (b j).val) A) :=
        Finset.sum_coe_sort _ _
      _ = _ := internal_chain_sum_eq_shifted_source_sum hd s (o j)
        (block_end_le_of_label_le L j.val (hI j.val j.property)) w hW (a j) (b j) (hab j)
  change (∑ A : (j : I) → ↥(B j), ∏ j : I, F j (A j)) = _
  rw [← Fintype.prod_sum F]
  have hrow (j : I) : (∑ A : ↥(B j), F j A) = c j * ∑ A : C j, T j A := by
    dsimp only [F]
    rw [← Finset.mul_sum, hsum]
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib, Fintype.prod_sum T]

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
