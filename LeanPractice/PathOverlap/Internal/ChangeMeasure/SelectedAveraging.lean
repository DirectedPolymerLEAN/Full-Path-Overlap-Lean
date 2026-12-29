module

public import LeanPractice.PathOverlap.WalkPinningChangeWeight
import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Tactic

/-! Uniform full-path averages for an arbitrary subset of physical blocks.
Every omitted block contributes exactly one, including an empty selected set. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem average_selected_physical_block_functions {d m : ℕ} (hd : 0 < d)
    (L : ℕ+) (I : Finset ℕ+) (hI : ∀ j ∈ I, j.val ≤ m)
    (H : I → WalkSteps d L.val → ℝ) :
    let e : I → Fin m := fun j => ⟨j.val.val - 1, by
      have hj := j.val.pos
      have hm := hI j.val j.property
      omega⟩
    (∑ s : WalkSteps d (m * L.val),
      ∏ j : I, H j (fun k => s (finProdFinEquiv (e j, k)))) /
        (2 * (d : ℝ)) ^ (m * L.val) =
      ∏ j : I, (∑ u : WalkSteps d L.val, H j u) / (2 * (d : ℝ)) ^ L.val := by
  let e : I → Fin m := fun j => ⟨j.val.val - 1, by
    have hj := j.val.pos
    have hm := hI j.val j.property
    omega⟩
  change (∑ s : WalkSteps d (m * L.val),
    ∏ j : I, H j (fun k => s (finProdFinEquiv (e j, k)))) /
      (2 * (d : ℝ)) ^ (m * L.val) = _
  let label (i : Fin m) : ℕ+ := ⟨i.val + 1, Nat.succ_pos _⟩
  let Hfull (i : Fin m) (u : WalkSteps d L.val) : ℝ :=
    if hi : label i ∈ I then H ⟨label i, hi⟩ u else 1
  have hpoint (s : WalkSteps d (m * L.val)) :
      (∏ j : I, H j (fun k => s (finProdFinEquiv (e j, k)))) =
        ∏ i : Fin m, Hfull i (fun k => s (finProdFinEquiv (i, k))) := by
    rw [prod_selected_positive_blocks I hI
      (fun j => H j (fun k => s (finProdFinEquiv (e j, k))))]
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [Hfull, label, e]
    split_ifs <;> first | rfl | contradiction
  have hunit : (∑ _u : WalkSteps d L.val, (1 : ℝ)) / (2 * (d : ℝ)) ^ L.val = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_walkSteps, mul_one]
    exact div_self (by positivity)
  have hmeans : (∏ i : Fin m, (∑ u : WalkSteps d L.val, Hfull i u) /
      (2 * (d : ℝ)) ^ L.val) =
      ∏ j : I, (∑ u : WalkSteps d L.val, H j u) / (2 * (d : ℝ)) ^ L.val := by
    rw [prod_selected_positive_blocks I hI
      (fun j => (∑ u : WalkSteps d L.val, H j u) / (2 * (d : ℝ)) ^ L.val)]
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [Hfull, label]
    split_ifs <;> first | rfl | contradiction | exact hunit
  calc
    _ = (∑ s : WalkSteps d (m * L.val),
        ∏ i : Fin m, Hfull i (fun k => s (finProdFinEquiv (i, k)))) /
          (2 * (d : ℝ)) ^ (m * L.val) :=
      congrArg (fun t : ℝ => t / (2 * (d : ℝ)) ^ (m * L.val))
        (Finset.sum_congr rfl (fun s _ => hpoint s))
    _ = _ := (average_walk_block_product hd Hfull).trans hmeans

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
