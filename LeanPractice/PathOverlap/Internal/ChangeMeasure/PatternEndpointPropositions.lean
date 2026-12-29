module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.PatternEndpointEquiv

/-! The characterized endpoint equivalence with a proposition as terminal
condition, matching the physical final-coordinate predicate directly. -/
open scoped Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem exists_pattern_endpoint_equiv_prop (l r : ℕ) (terminal : Prop) [htdec : Decidable terminal] :
    let S := (Finset.Icc l r).powerset.filter
      (fun A => A.Nonempty ∧ (if terminal then r ∈ A else True))
    let P := if terminal then (Finset.Icc l r).image (fun a => (a, r)) else
      ((Finset.Icc l r) ×ˢ (Finset.Icc l r)).filter (fun v : ℕ × ℕ => v.1 ≤ v.2)
    ∃ e : ↥S ≃ (Σ ab : ↥P, ↥((Finset.Ioo ab.val.1 ab.val.2).powerset)),
      (∀ A, (e A).1.val =
          (A.val.min' (Finset.mem_filter.mp A.property).2.1,
            A.val.max' (Finset.mem_filter.mp A.property).2.1) ∧
        (e A).2.val =
          (A.val.erase (A.val.min' (Finset.mem_filter.mp A.property).2.1)).erase
            (A.val.max' (Finset.mem_filter.mp A.property).2.1)) ∧
      (∀ z, (e.symm z).val = insert z.1.val.1 (insert z.1.val.2 z.2.val)) := by
  cases htdec with
  | isTrue ht => exact exists_pattern_endpoint_equiv l r true
  | isFalse ht => exact exists_pattern_endpoint_equiv l r false

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
