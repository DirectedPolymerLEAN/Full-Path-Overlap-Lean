module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.TerminalPatterns
import Mathlib.Tactic

/-! The same finite restrictions for a summand that uses proofs of membership
in the original carriers, such as a literal minimum of a nonempty pattern. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem sum_pi_filtered_dependent {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset α) (p : ι → α → Prop) [∀ i, DecidablePred (p i)]
    (F : ((i : ι) → ↥(S i)) → ℝ) :
    (∑ x : (i : ι) → ↥(S i), if ∀ i, p i (x i).val then F x else 0) =
      ∑ x : (i : ι) → ↥((S i).filter (p i)),
        F (fun i => ⟨(x i).val, (Finset.mem_filter.mp (x i).property).1⟩) := by
  rw [sum_pi_subtype_indicator (fun i (a : ↥(S i)) => p i a.val)]
  let e (i : ι) : {a : ↥(S i) // p i a.val} ≃ ↥((S i).filter (p i)) :=
    { toFun := fun a => ⟨a.val.val, Finset.mem_filter.mpr ⟨a.val.property, a.property⟩⟩
      invFun := fun a => ⟨⟨a.val, (Finset.mem_filter.mp a.property).1⟩,
        (Finset.mem_filter.mp a.property).2⟩
      left_inv := by intro a; rfl
      right_inv := by intro a; rfl }
  exact sum_pi_equiv_coordinates e (fun x => F (fun i => (x i).val))

theorem sum_pattern_families_terminal_dependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset (Finset ℕ)) (last : ι) (N : ℕ)
    (hbefore : ∀ i, i ≠ last → ∀ A ∈ S i, N ∉ A)
    (F : ((i : ι) → ↥(S i)) → ℝ) :
    (∑ x : (i : ι) → ↥(S i),
      if N ∈ Finset.univ.biUnion (fun i => (x i).val) then F x else 0) =
      ∑ x : (i : ι) → ↥((S i).filter (fun A => if i = last then N ∈ A else True)),
        F (fun i => ⟨(x i).val, (Finset.mem_filter.mp (x i).property).1⟩) := by
  calc
    _ = ∑ x : (i : ι) → ↥(S i),
        if ∀ i, (if i = last then N ∈ (x i).val else True) then F x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      have ht := terminal_mem_biUnion_iff (fun i => (x i).val) last N
        (fun i hi => hbefore i hi (x i).val (x i).property)
      have hp : (∀ i, if i = last then N ∈ (x i).val else True) ↔ N ∈ (x last).val := by
        constructor
        · intro h
          simpa only [ite_true] using h last
        · intro h i
          by_cases hi : i = last
          · subst i
            simpa only [ite_true] using h
          · simp only [hi, ite_false]
      simp only [ht, hp]
    _ = _ := sum_pi_filtered_dependent S
      (fun i A => if i = last then N ∈ A else True) F

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
