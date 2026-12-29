module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.CoordinateFilters
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-! The mark at the full horizon belongs to the last physical block. Its
indicator is retained exactly when restricting the last pattern coordinate. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem terminal_mem_biUnion_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Finset ℕ) (last : ι) (N : ℕ)
    (hbefore : ∀ i, i ≠ last → N ∉ A i) :
    N ∈ Finset.univ.biUnion A ↔ N ∈ A last := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    by_cases he : i = last
    · simpa only [he] using hi
    · exact False.elim (hbefore i he hi)
  · intro h
    exact Finset.mem_biUnion.mpr ⟨last, Finset.mem_univ _, h⟩

theorem sum_pattern_families_with_terminal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset (Finset ℕ)) (last : ι) (N : ℕ)
    (hbefore : ∀ i, i ≠ last → ∀ A ∈ S i, N ∉ A)
    (F : (ι → Finset ℕ) → ℝ) :
    (∑ x : (i : ι) → ↥(S i),
      if N ∈ Finset.univ.biUnion (fun i => (x i).val)
        then F (fun i => (x i).val) else 0) =
      ∑ x : (i : ι) → ↥((S i).filter (fun A => if i = last then N ∈ A else True)),
        F (fun i => (x i).val) := by
  calc
    _ = ∑ x : (i : ι) → ↥(S i),
        if ∀ i, (if i = last then N ∈ (x i).val else True)
          then F (fun i => (x i).val) else 0 := by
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
    _ = _ := sum_pi_filtered_coordinates S
      (fun i A => if i = last then N ∈ A else True) F

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
