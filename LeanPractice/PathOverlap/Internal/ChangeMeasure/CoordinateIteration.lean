module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.CoordinateSums
import Mathlib.Tactic

/-! Finite removal of block penalties. The slice inequality is explicitly
conditional here; the actual renewal slice comparisons are supplied separately. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

/-- Sum one coordinate while retaining every dependence of the weight on
its two neighboring coordinates. Only the other penalties are constant. -/
theorem remove_one_coordinate_penalty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ i, Fintype (α i)]
    (W : (∀ j, α j) → ℝ) (p : ∀ i, α i → ℝ) (r : ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (i : ι) (S : Finset ι) (hi : i ∉ S)
    (hslice : ∀ y : ∀ j : {j // j ≠ i}, α j.val,
      (∑ a : α i, W ((Equiv.piSplitAt i α).symm (a, y)) * p i a) ≤
        r * ∑ a : α i, W ((Equiv.piSplitAt i α).symm (a, y))) :
    (∑ x : ∀ j, α j, W x * ∏ j ∈ insert i S, p j (x j)) ≤
      r * ∑ x : ∀ j, α j, W x * ∏ j ∈ S, p j (x j) := by
  let P (y : ∀ j : {j // j ≠ i}, α j.val) : ℝ :=
    ∏ j ∈ S.attach, p j.val (y ⟨j.val, by
      intro h
      exact hi (h ▸ j.property)⟩)
  have hP (y : ∀ j : {j // j ≠ i}, α j.val) : 0 ≤ P y :=
    Finset.prod_nonneg (fun j _ => hp j.val _)
  have hprod (a : α i) (y : ∀ j : {j // j ≠ i}, α j.val) :
      (∏ j ∈ S, p j (((Equiv.piSplitAt i α).symm (a, y)) j)) = P y :=
    prod_other_coordinates α p i S hi a y
  have hprod' (a : α i) (y : ∀ j : {j // j ≠ i}, α j.val) :
      (∏ j ∈ insert i S, p j (((Equiv.piSplitAt i α).symm (a, y)) j)) =
        p i a * P y := by
    rw [Finset.prod_insert hi, hprod]
    simp only [Equiv.piSplitAt_symm_apply, dite_true]
  rw [sum_pi_split_coordinate α i,
    sum_pi_split_coordinate α i (fun x => W x * ∏ j ∈ S, p j (x j))]
  simp_rw [hprod', hprod, ← mul_assoc, ← Finset.sum_mul]
  calc
    _ ≤ ∑ y : ∀ j : {j // j ≠ i}, α j.val,
        (r * ∑ a : α i, W ((Equiv.piSplitAt i α).symm (a, y))) * P y :=
      Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (hslice y) (hP y))
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring

/-- Iterating all finite coordinate slices preserves the same unpenalized
weight. This algebra assumes no independence or product form for W. -/
theorem finite_coordinate_penalty_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ i, Fintype (α i)]
    (W : (∀ j, α j) → ℝ) (p : ∀ i, α i → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hp : ∀ i a, 0 ≤ p i a)
    (hslice : ∀ (i : ι) (y : ∀ j : {j // j ≠ i}, α j.val),
      (∑ a : α i, W ((Equiv.piSplitAt i α).symm (a, y)) * p i a) ≤
        r * ∑ a : α i, W ((Equiv.piSplitAt i α).symm (a, y)))
    (S : Finset ι) :
    (∑ x : ∀ j, α j, W x * ∏ j ∈ S, p j (x j)) ≤
      r ^ S.card * ∑ x : ∀ j, α j, W x := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, mul_one, Finset.card_empty, pow_zero, one_mul, le_refl]
  | @insert i S hi ih =>
    have hone := remove_one_coordinate_penalty α W p r hp i S hi (hslice i)
    apply hone.trans
    calc
      _ ≤ r * (r ^ S.card * ∑ x : ∀ j, α j, W x) :=
        mul_le_mul_of_nonneg_left ih hr
      _ = _ := by rw [Finset.card_insert_of_notMem hi, pow_succ]; ring

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
