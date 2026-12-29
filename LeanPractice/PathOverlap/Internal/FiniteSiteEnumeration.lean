module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-! A fixed finite spatial enumeration and its initial segments. No random realization enters it. -/

namespace LeanPractice.PathOverlap.Internal
public section
variable {G : Type*}

@[expose] noncomputable def enumeratedSite (s : Finset G) (i : Fin s.card) : G :=
  (s.equivFin.symm i).val

theorem enumeratedSite_mem (s : Finset G) (i : Fin s.card) : enumeratedSite s i ∈ s :=
  (s.equivFin.symm i).property

theorem enumeratedSite_injective (s : Finset G) : Function.Injective (enumeratedSite s) := by
  intro i j h
  apply s.equivFin.symm.injective
  exact Subtype.ext h

theorem enumeratedSite_surjective (s : Finset G) (x : G) (hx : x ∈ s) :
    ∃ i : Fin s.card, enumeratedSite s i = x := by
  refine ⟨s.equivFin ⟨x, hx⟩, ?_⟩
  simp only [enumeratedSite, Equiv.symm_apply_apply]

variable [DecidableEq G]

@[expose] noncomputable def sitePrefix (s : Finset G) (n : ℕ) : Finset G :=
  (Finset.univ.filter (fun i : Fin s.card => i.val < n)).image (enumeratedSite s)

theorem mem_sitePrefix (s : Finset G) (n : ℕ) (x : G) :
    x ∈ sitePrefix s n ↔ ∃ i : Fin s.card, i.val < n ∧ enumeratedSite s i = x := by
  unfold sitePrefix
  constructor
  · intro hx
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
    exact ⟨i, (Finset.mem_filter.mp hi).2, hix⟩
  · rintro ⟨i, hi, rfl⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

theorem sitePrefix_zero (s : Finset G) : sitePrefix s 0 = ∅ := by
  ext x
  simp only [mem_sitePrefix, Nat.not_lt_zero, false_and, exists_false, Finset.notMem_empty]

theorem sitePrefix_subset (s : Finset G) (n : ℕ) : sitePrefix s n ⊆ s := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := (mem_sitePrefix s n x).mp hx
  exact enumeratedSite_mem s i

theorem sitePrefix_of_card_le (s : Finset G) (n : ℕ) (hn : s.card ≤ n) : sitePrefix s n = s := by
  apply Finset.Subset.antisymm (sitePrefix_subset s n)
  intro x hx
  obtain ⟨i, rfl⟩ := enumeratedSite_surjective s x hx
  exact (mem_sitePrefix s n _).mpr ⟨i, i.isLt.trans_le hn, rfl⟩

theorem sitePrefix_full (s : Finset G) : sitePrefix s s.card = s :=
  sitePrefix_of_card_le s s.card le_rfl

theorem sitePrefix_mono (s : Finset G) {n m : ℕ} (hnm : n ≤ m) : sitePrefix s n ⊆ sitePrefix s m := by
  intro x hx
  obtain ⟨i, hi, hix⟩ := (mem_sitePrefix s n x).mp hx
  exact (mem_sitePrefix s m x).mpr ⟨i, hi.trans_le hnm, hix⟩

theorem enumeratedSite_notMem_prefix (s : Finset G) (i : Fin s.card) :
    enumeratedSite s i ∉ sitePrefix s i.val := by
  intro h
  obtain ⟨j, hj, hji⟩ := (mem_sitePrefix s i.val _).mp h
  have hval := congrArg Fin.val (enumeratedSite_injective s hji)
  omega

theorem sitePrefix_succ (s : Finset G) (i : Fin s.card) :
    sitePrefix s (i.val + 1) = insert (enumeratedSite s i) (sitePrefix s i.val) := by
  ext x
  rw [mem_sitePrefix, Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, hji⟩
    by_cases heq : j = i
    · left
      simpa only [heq] using hji.symm
    · right
      have hlt : j.val < i.val := by
        have hne : j.val ≠ i.val := fun h => heq (Fin.ext h)
        omega
      exact (mem_sitePrefix s i.val x).mpr ⟨j, hlt, hji⟩
  · rintro (rfl | hx)
    · exact ⟨i, by omega, rfl⟩
    · obtain ⟨j, hj, hji⟩ := (mem_sitePrefix s i.val x).mp hx
      exact ⟨j, by omega, hji⟩

@[expose] noncomputable def cyclicSite (s : Finset G) (hs : s.Nonempty) (n : ℕ) : G :=
  enumeratedSite s ⟨n % s.card, Nat.mod_lt _ (Finset.card_pos.mpr hs)⟩

omit [DecidableEq G] in
theorem cyclicSite_lt (s : Finset G) (hs : s.Nonempty) (n : ℕ) (hn : n < s.card) :
    cyclicSite s hs n = enumeratedSite s ⟨n, hn⟩ := by
  unfold cyclicSite
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hn)

omit [DecidableEq G] in
theorem cyclicSite_injOn_range (s : Finset G) (hs : s.Nonempty) :
    Set.InjOn (cyclicSite s hs) (Finset.range s.card : Set ℕ) := by
  intro i hi j hj heq
  rw [cyclicSite_lt s hs i (Finset.mem_range.mp hi), cyclicSite_lt s hs j (Finset.mem_range.mp hj)] at heq
  exact congrArg Fin.val (enumeratedSite_injective s heq)

theorem cyclicSite_image_range (s : Finset G) (hs : s.Nonempty) :
    (Finset.range s.card).image (cyclicSite s hs) = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [cyclicSite_lt s hs i (Finset.mem_range.mp hi)]
    exact enumeratedSite_mem s _
  · intro hx
    obtain ⟨i, rfl⟩ := enumeratedSite_surjective s x hx
    refine Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, ?_⟩
    exact cyclicSite_lt s hs i.val i.isLt

theorem cyclicSite_notMem_prefix (s : Finset G) (hs : s.Nonempty) (n : ℕ) (hn : n < s.card) :
    cyclicSite s hs n ∉ sitePrefix s n := by
  rw [cyclicSite_lt s hs n hn]
  exact enumeratedSite_notMem_prefix s ⟨n, hn⟩

theorem sitePrefix_succ_cyclicSite (s : Finset G) (hs : s.Nonempty) (n : ℕ) (hn : n < s.card) :
    sitePrefix s (n + 1) = insert (cyclicSite s hs n) (sitePrefix s n) := by
  rw [cyclicSite_lt s hs n hn]
  exact sitePrefix_succ s ⟨n, hn⟩

end
end LeanPractice.PathOverlap.Internal
