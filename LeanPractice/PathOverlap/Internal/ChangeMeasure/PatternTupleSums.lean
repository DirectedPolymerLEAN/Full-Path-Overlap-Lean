module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.PatternEndpointPropositions
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.CoordinateReindexing
import Mathlib.Tactic

/-! A finite family of nonempty physical-block patterns is reindexed by its
endpoint pairs and its strict internal marks. The terminal flag fixes the exit
of that coordinate. No probabilistic independence or sign assumption is used. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem sum_interval_patterns_by_endpoint_tuples {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l r : ι → ℕ) (terminal : ι → Prop) [DecidablePred terminal] (F : (ι → Finset ℕ) → ℝ) :
    let S := fun i => (Finset.Icc (l i) (r i)).powerset.filter
      (fun A => A.Nonempty ∧ (if terminal i then r i ∈ A else True))
    let P := fun i => if terminal i then
      (Finset.Icc (l i) (r i)).image (fun a => (a, r i)) else
      ((Finset.Icc (l i) (r i)) ×ˢ (Finset.Icc (l i) (r i))).filter
        (fun v : ℕ × ℕ => v.1 ≤ v.2)
    (∑ A : (i : ι) → ↥(S i), F (fun i => (A i).val)) =
      ∑ ab : (i : ι) → ↥(P i),
        ∑ B : (i : ι) → ↥((Finset.Ioo (ab i).val.1 (ab i).val.2).powerset),
          F (fun i => insert (ab i).val.1 (insert (ab i).val.2 (B i).val)) := by
  intro S P
  have hex (i : ι) :
      ∃ e : ↥(S i) ≃ (Σ ab : ↥(P i), ↥((Finset.Ioo ab.val.1 ab.val.2).powerset)),
        ∀ z, (e.symm z).val = insert z.1.val.1 (insert z.1.val.2 z.2.val) := by
    obtain ⟨e, _hforward, hinverse⟩ := exists_pattern_endpoint_equiv_prop (l i) (r i) (terminal i)
    exact ⟨e, hinverse⟩
  choose e hi using hex
  calc
    _ = ∑ z : (i : ι) → Σ ab : ↥(P i), ↥((Finset.Ioo ab.val.1 ab.val.2).powerset),
        F (fun i => ((e i).symm (z i)).val) :=
      sum_pi_equiv_coordinates e (fun A => F (fun i => (A i).val))
    _ = ∑ ab : (i : ι) → ↥(P i),
        ∑ B : (i : ι) → ↥((Finset.Ioo (ab i).val.1 (ab i).val.2).powerset),
          F (fun i => ((e i).symm ⟨ab i, B i⟩).val) := sum_pi_sigma_coordinates _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ab _
      apply Finset.sum_congr rfl
      intro B _
      apply congrArg F
      funext i
      exact hi i ⟨ab i, B i⟩

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
