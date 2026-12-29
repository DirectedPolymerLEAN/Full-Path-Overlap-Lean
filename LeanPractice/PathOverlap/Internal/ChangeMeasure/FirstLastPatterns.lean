module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Unique first and last marks of a nonempty physical interval pattern.
Equal endpoints retain the singleton pattern and its empty interior. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

/-- A nonempty finite set is reconstructed from its endpoints and open interior. -/
theorem insert_first_last_erase (A : Finset ℕ) (hA : A.Nonempty) :
    insert (A.min' hA) (insert (A.max' hA)
      ((A.erase (A.min' hA)).erase (A.max' hA))) = A := by
  ext k
  have hmin := A.min'_mem hA
  have hmax := A.max'_mem hA
  by_cases ha : k = A.min' hA
  · subst k
    simp only [Finset.mem_insert, true_or, hmin]
  · by_cases hb : k = A.max' hA
    · subst k
      simp only [Finset.mem_insert, eq_self, true_or, or_true, hmax]
    · simp only [Finset.mem_insert, Finset.mem_erase]
      tauto

/-- Exact finite summation over the first mark, the last mark, and all
strictly internal marks. There is no asymptotic or probability assumption. -/
theorem sum_nonempty_interval_patterns (l r : ℕ) (f : Finset ℕ → ℝ) :
    (∑ A ∈ (Finset.Icc l r).powerset.filter Finset.Nonempty, f A) =
      ∑ a ∈ Finset.Icc l r, ∑ b ∈ Finset.Icc a r,
        ∑ B ∈ (Finset.Ioo a b).powerset, f (insert a (insert b B)) := by
  let T : Finset (Σ _a : ℕ, Σ _b : ℕ, Finset ℕ) :=
    (Finset.Icc l r).sigma (fun a =>
      (Finset.Icc a r).sigma (fun b => (Finset.Ioo a b).powerset))
  have hsum : (∑ t ∈ T, f (insert t.1 (insert t.2.1 t.2.2))) =
      ∑ a ∈ Finset.Icc l r, ∑ b ∈ Finset.Icc a r,
        ∑ B ∈ (Finset.Ioo a b).powerset, f (insert a (insert b B)) := by
    dsimp only [T]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_sigma]
  rw [← hsum]
  let toTuple (A : Finset ℕ) (hA : A ∈ (Finset.Icc l r).powerset.filter Finset.Nonempty) :
      Σ _a : ℕ, Σ _b : ℕ, Finset ℕ :=
    let hn := (Finset.mem_filter.mp hA).2
    ⟨A.min' hn, A.max' hn, (A.erase (A.min' hn)).erase (A.max' hn)⟩
  apply Finset.sum_bij toTuple
  · intro A hA
    obtain ⟨hsub, hn⟩ := Finset.mem_filter.mp hA
    have hsub' := Finset.mem_powerset.mp hsub
    have ha := Finset.mem_Icc.mp (hsub' (A.min'_mem hn))
    have hb := Finset.mem_Icc.mp (hsub' (A.max'_mem hn))
    dsimp only [T, toTuple]
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_Icc.mpr ha, Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_Icc.mpr ⟨A.min'_le_max' hn, hb.2⟩
    · apply Finset.mem_powerset.mpr
      intro k hk
      obtain ⟨hneB, hneA, hkA⟩ := Finset.mem_erase.mp hk |>.imp_right Finset.mem_erase.mp
      have hlo := A.min'_le k hkA
      have hhi := A.le_max' k hkA
      change k ∈ Finset.Ioo (A.min' hn) (A.max' hn)
      exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  · intro A hA C hC heq
    have hnA := (Finset.mem_filter.mp hA).2
    have hnC := (Finset.mem_filter.mp hC).2
    have hre := congrArg (fun t : Σ _a : ℕ, Σ _b : ℕ, Finset ℕ =>
      insert t.1 (insert t.2.1 t.2.2)) heq
    dsimp only [toTuple] at hre
    rw [insert_first_last_erase A hnA, insert_first_last_erase C hnC] at hre
    exact hre
  · intro t ht
    obtain ⟨ha, hb, hB⟩ := Finset.mem_sigma.mp ht |>.imp_right Finset.mem_sigma.mp
    obtain ⟨hl, har⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hab, hbr⟩ := Finset.mem_Icc.mp hb
    have hsub := Finset.mem_powerset.mp hB
    let A := insert t.1 (insert t.2.1 t.2.2)
    have hn : A.Nonempty := Finset.insert_nonempty _ _
    have hAsub : A ⊆ Finset.Icc l r := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ha
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · exact Finset.mem_Icc.mpr ⟨hl.trans hab, hbr⟩
        · have h := Finset.mem_Ioo.mp (hsub hk)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hA : A ∈ (Finset.Icc l r).powerset.filter Finset.Nonempty :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAsub, hn⟩
    have hmin : A.min' hn = t.1 := by
      apply (Finset.min'_eq_iff A hn t.1).mpr
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact le_rfl
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hab
        · exact (Finset.mem_Ioo.mp (hsub hk)).1.le
    have hmax : A.max' hn = t.2.1 := by
      apply (Finset.max'_eq_iff A hn t.2.1).mpr
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hab
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · exact le_rfl
        · exact (Finset.mem_Ioo.mp (hsub hk)).2.le
    have herase : (A.erase t.1).erase t.2.1 = t.2.2 := by
      ext k
      have hn1 : k ∈ t.2.2 → k ≠ t.1 := fun hk =>
        ne_of_gt (Finset.mem_Ioo.mp (hsub hk)).1
      have hn2 : k ∈ t.2.2 → k ≠ t.2.1 := fun hk =>
        ne_of_lt (Finset.mem_Ioo.mp (hsub hk)).2
      simp only [A, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hb', ha', hk | hk | hk⟩
        · exact False.elim (ha' hk)
        · exact False.elim (hb' hk)
        · exact hk
      · intro hk
        exact ⟨hn2 hk, hn1 hk, Or.inr (Or.inr hk)⟩
    refine ⟨A, hA, ?_⟩
    dsimp only [toTuple]
    rw [hmin, hmax, herase]
  · intro A hA
    dsimp only [toTuple]
    rw [insert_first_last_erase]

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
