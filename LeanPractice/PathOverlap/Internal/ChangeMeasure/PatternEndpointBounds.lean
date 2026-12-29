module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Finite endpoint and open-interior bounds

The minimum, maximum, insertion and double-erasure arguments adapt the earlier
Codex proof of `sum_nonempty_interval_patterns` in `FirstLastPatterns.lean`.
The restriction on the terminal pair requires no extra interval-order assumption.
-/

open scoped Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

public section

/-- Both finite pair carriers express ordered endpoints in the closed interval;
the terminal carrier additionally fixes the second endpoint to r. -/
theorem mem_pattern_endpoint_pairs_iff (l r : ℕ) (t : Bool) (ab : ℕ × ℕ) :
    let P := if t then (Finset.Icc l r).image (fun a => (a, r)) else
      ((Finset.Icc l r) ×ˢ (Finset.Icc l r)).filter (fun v : ℕ × ℕ => v.1 ≤ v.2)
    ab ∈ P ↔ l ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ r ∧ (if t then ab.2 = r else True) := by
  intro P
  rcases ab with ⟨a, b⟩
  cases t
  · change (a, b) ∈ ((Finset.Icc l r) ×ˢ (Finset.Icc l r)).filter
        (fun v : ℕ × ℕ => v.1 ≤ v.2) ↔ l ≤ a ∧ a ≤ b ∧ b ≤ r ∧ True
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hla, _har⟩, ⟨_hlb, hbr⟩⟩, hab⟩
      exact ⟨hla, hab, hbr, trivial⟩
    · rintro ⟨hla, hab, hbr, _⟩
      exact ⟨⟨⟨hla, hab.trans hbr⟩, ⟨hla.trans hab, hbr⟩⟩, hab⟩
  · change (a, b) ∈ (Finset.Icc l r).image (fun a => (a, r)) ↔
      l ≤ a ∧ a ≤ b ∧ b ≤ r ∧ b = r
    constructor
    · intro h
      obtain ⟨c, hc, he⟩ := Finset.mem_image.mp h
      have hca := congrArg Prod.fst he
      have hrb := congrArg Prod.snd he
      dsimp only at hca hrb
      subst c
      subst b
      obtain ⟨hla, har⟩ := Finset.mem_Icc.mp hc
      exact ⟨hla, har, le_rfl, rfl⟩
    · rintro ⟨hla, hab, hbr, hbeq⟩
      refine Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨hla, hab.trans hbr⟩, ?_⟩
      exact Prod.ext rfl hbeq.symm

/-- Removing both actual endpoints leaves only strictly internal marks. -/
theorem erased_endpoints_subset_Ioo (A : Finset ℕ) (hA : A.Nonempty) :
    (A.erase (A.min' hA)).erase (A.max' hA) ⊆ Finset.Ioo (A.min' hA) (A.max' hA) := by
  intro k hk
  obtain ⟨hneB, hke⟩ := Finset.mem_erase.mp hk
  obtain ⟨hneA, hkA⟩ := Finset.mem_erase.mp hke
  have hlo := A.min'_le k hkA
  have hhi := A.le_max' k hkA
  exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩

/-- Inserting interval endpoints around a strictly internal set stays in the interval. -/
theorem insert_endpoints_subset_Icc {l r a b : ℕ} (B : Finset ℕ)
    (hla : l ≤ a) (hab : a ≤ b) (hbr : b ≤ r) (hB : B ⊆ Finset.Ioo a b) :
    insert a (insert b B) ⊆ Finset.Icc l r := by
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl | hk
  · exact Finset.mem_Icc.mpr ⟨hla, hab.trans hbr⟩
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_Icc.mpr ⟨hla.trans hab, hbr⟩
    · have h := Finset.mem_Ioo.mp (hB hk)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- The inserted endpoints are exactly the minimum and maximum; double erasure
recovers the entire interior, also when the endpoints coincide. -/
theorem insert_endpoints_min_max_erase (a b : ℕ) (B : Finset ℕ)
    (hab : a ≤ b) (hB : B ⊆ Finset.Ioo a b) :
    let A := insert a (insert b B)
    let hA : A.Nonempty := Finset.insert_nonempty _ _
    A.min' hA = a ∧ A.max' hA = b ∧ (A.erase a).erase b = B := by
  intro A hA
  have hmin : A.min' hA = a := by
    apply (Finset.min'_eq_iff A hA a).mpr
    refine ⟨Finset.mem_insert_self _ _, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact le_rfl
    · rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hab
      · exact (Finset.mem_Ioo.mp (hB hk)).1.le
  have hmax : A.max' hA = b := by
    apply (Finset.max'_eq_iff A hA b).mpr
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hab
    · rcases Finset.mem_insert.mp hk with rfl | hk
      · exact le_rfl
      · exact (Finset.mem_Ioo.mp (hB hk)).2.le
  refine ⟨hmin, hmax, ?_⟩
  ext k
  have hna : k ∈ B → k ≠ a := fun hk => ne_of_gt (Finset.mem_Ioo.mp (hB hk)).1
  have hnb : k ∈ B → k ≠ b := fun hk => ne_of_lt (Finset.mem_Ioo.mp (hB hk)).2
  simp only [A, Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨hb', ha', hk | hk | hk⟩
    · exact False.elim (ha' hk)
    · exact False.elim (hb' hk)
    · exact hk
  · intro hk
    exact ⟨hnb hk, hna hk, Or.inr (Or.inr hk)⟩

/-- Raw endpoint and interior values determine an element of the dependent carrier. -/
theorem endpoint_sigma_ext {P : Finset (ℕ × ℕ)}
    (x y : Σ ab : ↥P, ↥((Finset.Ioo ab.val.1 ab.val.2).powerset))
    (hfirst : x.1.val = y.1.val) (hsecond : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨⟨ab, hab⟩, ⟨B, hB⟩⟩
  rcases y with ⟨⟨cd, hcd⟩, ⟨C, hC⟩⟩
  dsimp only at hfirst hsecond
  cases hfirst
  cases hsecond
  rfl

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
