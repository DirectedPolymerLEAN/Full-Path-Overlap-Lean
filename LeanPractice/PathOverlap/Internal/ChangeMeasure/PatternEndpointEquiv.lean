module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.PatternEndpointBounds
public import Mathlib.Logic.Equiv.Defs
import LeanPractice.PathOverlap.Internal.ChangeMeasure.FirstLastPatterns
import Mathlib.Tactic

/-!
# Canonical first/last endpoint and open-interior equivalence

The witness has literal minimum/maximum/erasure and insertion maps. The terminal
flag fixes the last mark to r. No interval-order assumption or fallback is used.
The left inverse uses the earlier Codex result in `FirstLastPatterns.lean`.
-/

open scoped Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

public section

/-- Every nonempty interval pattern corresponds canonically to its endpoint pair
and open interior, with the terminal endpoint fixed exactly when requested. -/
theorem exists_pattern_endpoint_equiv (l r : ℕ) (t : Bool) :
    let S := (Finset.Icc l r).powerset.filter
      (fun A => A.Nonempty ∧ (if t then r ∈ A else True))
    let P := if t then (Finset.Icc l r).image (fun a => (a, r)) else
      ((Finset.Icc l r) ×ˢ (Finset.Icc l r)).filter (fun v : ℕ × ℕ => v.1 ≤ v.2)
    ∃ e : ↥S ≃ (Σ ab : ↥P, ↥((Finset.Ioo ab.val.1 ab.val.2).powerset)),
      (∀ A, (e A).1.val =
          (A.val.min' (Finset.mem_filter.mp A.property).2.1,
            A.val.max' (Finset.mem_filter.mp A.property).2.1) ∧
        (e A).2.val =
          (A.val.erase (A.val.min' (Finset.mem_filter.mp A.property).2.1)).erase
            (A.val.max' (Finset.mem_filter.mp A.property).2.1)) ∧
      (∀ z, (e.symm z).val = insert z.1.val.1 (insert z.1.val.2 z.2.val)) := by
  intro S P
  let F (A : ↥S) : Σ ab : ↥P, ↥((Finset.Ioo ab.val.1 ab.val.2).powerset) := by
    have hs := Finset.mem_powerset.mp (Finset.mem_filter.mp A.property).1
    have hn := (Finset.mem_filter.mp A.property).2.1
    have hterminal := (Finset.mem_filter.mp A.property).2.2
    let ab := (A.val.min' hn, A.val.max' hn)
    have hp : ab ∈ P := by
      apply (mem_pattern_endpoint_pairs_iff l r t ab).mpr
      have ha := Finset.mem_Icc.mp (hs (A.val.min'_mem hn))
      have hb := Finset.mem_Icc.mp (hs (A.val.max'_mem hn))
      refine ⟨ha.1, A.val.min'_le_max' hn, hb.2, ?_⟩
      cases t
      · trivial
      · have hr : r ∈ A.val := hterminal
        exact le_antisymm hb.2 (A.val.le_max' r hr)
    exact ⟨⟨ab, hp⟩, ⟨(A.val.erase (A.val.min' hn)).erase (A.val.max' hn),
      Finset.mem_powerset.mpr (erased_endpoints_subset_Ioo A.val hn)⟩⟩
  let G (z : Σ ab : ↥P, ↥((Finset.Ioo ab.val.1 ab.val.2).powerset)) : ↥S := by
    have hp := (mem_pattern_endpoint_pairs_iff l r t z.1.val).mp z.1.property
    have hB := Finset.mem_powerset.mp z.2.property
    refine ⟨insert z.1.val.1 (insert z.1.val.2 z.2.val), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_powerset.mpr
        (insert_endpoints_subset_Icc z.2.val hp.1 hp.2.1 hp.2.2.1 hB)
    · refine ⟨Finset.insert_nonempty _ _, ?_⟩
      cases t
      · trivial
      · have hb : z.1.val.2 = r := hp.2.2.2
        rw [← hb]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hleft : Function.LeftInverse G F := by
    intro A
    apply Subtype.ext
    change insert (A.val.min' (Finset.mem_filter.mp A.property).2.1)
      (insert (A.val.max' (Finset.mem_filter.mp A.property).2.1)
        ((A.val.erase (A.val.min' (Finset.mem_filter.mp A.property).2.1)).erase
          (A.val.max' (Finset.mem_filter.mp A.property).2.1))) = A.val
    exact insert_first_last_erase A.val _
  have hright : Function.RightInverse G F := by
    intro z
    have hp := (mem_pattern_endpoint_pairs_iff l r t z.1.val).mp z.1.property
    have hB := Finset.mem_powerset.mp z.2.property
    have hc := insert_endpoints_min_max_erase z.1.val.1 z.1.val.2 z.2.val hp.2.1 hB
    have hn : (G z).val.Nonempty := (Finset.mem_filter.mp (G z).property).2.1
    have hmin : (G z).val.min' hn = z.1.val.1 := hc.1
    have hmax : (G z).val.max' hn = z.1.val.2 := hc.2.1
    apply endpoint_sigma_ext
    · change ((G z).val.min' hn, (G z).val.max' hn) = z.1.val
      exact Prod.ext hmin hmax
    · change (((G z).val.erase ((G z).val.min' hn)).erase ((G z).val.max' hn)) = z.2.val
      rw [hmin, hmax]
      exact hc.2.2
  let e : ↥S ≃ (Σ ab : ↥P, ↥((Finset.Ioo ab.val.1 ab.val.2).powerset)) :=
    { toFun := F, invFun := G, left_inv := hleft, right_inv := hright }
  refine ⟨e, ?_, ?_⟩
  · intro A
    exact ⟨rfl, rfl⟩
  · intro z
    rfl

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
