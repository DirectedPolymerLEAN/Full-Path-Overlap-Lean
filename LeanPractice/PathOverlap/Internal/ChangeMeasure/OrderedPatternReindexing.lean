module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.PhysicalFamilyReindexing
public import LeanPractice.PathOverlap.Internal.RenewalComparison.FiniteChains
import Mathlib.Tactic

/-!
# Order-preserving reindexing of the reduced nonempty-pattern sum

This extends the full-union transport to each filtered union of earlier labels.
The summand uses the actual minimum and remaining chain of every nonempty set.
No predecessor identity, pointwise bound or endpoint estimate is assumed.
-/

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

open LeanPractice.PathOverlap.Internal.RenewalComparison

public section

/-- Every earlier-label union is retained by an order equivalence. -/
theorem filtered_biUnion_orderIso {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    [Fintype ι] [Fintype κ] (e : κ ≃o ι) (A : ι → Finset ℕ) (j : κ) :
    (Finset.univ.filter (fun i => i < e j)).biUnion A =
      (Finset.univ.filter (fun i => i < j)).biUnion (fun i => A (e i)) := by
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hk⟩
    refine ⟨e.symm i, ?_, ?_⟩
    · exact e.lt_iff_lt.mp (by simpa only [e.apply_symm_apply] using hi)
    · simpa only [e.apply_symm_apply] using hk
  · rintro ⟨i, hi, hk⟩
    exact ⟨e i, e.strictMono hi, hk⟩

/-- Any increasing enumeration of the selected physical labels ends at m. -/
theorem physical_block_orderIso_last_eq (I : Finset ℕ+) (m : ℕ+)
    (hI : I ⊆ Finset.Icc 1 m) (hm : m ∈ I) (n : ℕ)
    (e : Fin (n + 1) ≃o ↥I) : (e (Fin.last n)).val = m := by
  apply le_antisymm
  · exact (Finset.mem_Icc.mp (hI (e (Fin.last n)).property)).2
  · have h := e.monotone (Fin.le_last (e.symm ⟨m, hm⟩))
    have hv : (e (e.symm ⟨m, hm⟩)).val ≤ (e (Fin.last n)).val := h
    simpa only [e.apply_symm_apply] using hv

/-- Reindex the complete reduced pattern sum while preserving every actual
minimum, filtered predecessor union, remaining chain and terminal indicator. -/
theorem reduced_pattern_sum_orderIso {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (C : ι → Finset ℕ) (e : κ ≃o ι) (K : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (N : ℕ) :
    let S := fun i => (C i).powerset.filter Finset.Nonempty
    (∑ A : (i : ι) → ↥(S i),
      if N ∈ Finset.univ.biUnion (fun i => (A i).val) then
        ∏ i, K ((A i).val.min' (Finset.mem_filter.mp (A i).property).2 -
          (((Finset.univ.filter (fun k => k < i)).biUnion (fun k => (A k).val)).sup id)) *
            finiteChainWeight w ((A i).val.min' (Finset.mem_filter.mp (A i).property).2)
              ((A i).val.erase ((A i).val.min' (Finset.mem_filter.mp (A i).property).2))
      else 0) =
      ∑ B : (j : κ) → ↥(S (e j)),
        if N ∈ Finset.univ.biUnion (fun j => (B j).val) then
          ∏ j, K ((B j).val.min' (Finset.mem_filter.mp (B j).property).2 -
            (((Finset.univ.filter (fun k => k < j)).biUnion (fun k => (B k).val)).sup id)) *
              finiteChainWeight w ((B j).val.min' (Finset.mem_filter.mp (B j).property).2)
                ((B j).val.erase ((B j).val.min' (Finset.mem_filter.mp (B j).property).2))
        else 0 := by
  intro S
  let E := Equiv.piCongrLeft (fun i => ↥(S i)) e.toEquiv
  let H (A : (i : ι) → ↥(S i)) (i : ι) : ℝ :=
    K ((A i).val.min' (Finset.mem_filter.mp (A i).property).2 -
      (((Finset.univ.filter (fun k => k < i)).biUnion (fun k => (A k).val)).sup id)) *
        finiteChainWeight w ((A i).val.min' (Finset.mem_filter.mp (A i).property).2)
          ((A i).val.erase ((A i).val.min' (Finset.mem_filter.mp (A i).property).2))
  change (∑ A, if N ∈ Finset.univ.biUnion (fun i => (A i).val) then ∏ i, H A i else 0) = _
  rw [← E.sum_comp (fun A =>
    if N ∈ Finset.univ.biUnion (fun i => (A i).val) then ∏ i, H A i else 0)]
  apply Finset.sum_congr rfl
  intro B _
  have hp (j : κ) : E B (e j) = B j :=
    Equiv.piCongrLeft_apply_apply (fun i => ↥(S i)) e.toEquiv B j
  have hcomp : (fun j => (E B (e j)).val) = (fun j => (B j).val) :=
    funext (fun j => congrArg Subtype.val (hp j))
  have hu := biUnion_equiv_reindex e.toEquiv (fun i => (E B i).val)
  change Finset.univ.biUnion (fun i => (E B i).val) =
    Finset.univ.biUnion (fun j => (E B (e j)).val) at hu
  rw [hcomp] at hu
  rw [hu]
  split_ifs
  · rw [← e.toEquiv.prod_comp (H (E B))]
    apply Finset.prod_congr rfl
    intro j _
    dsimp only [H]
    simp only [OrderIso.coe_toEquiv]
    have hpre := filtered_biUnion_orderIso e (fun i => (E B i).val) j
    rw [hcomp] at hpre
    simp only [hp, hpre]
  · rfl

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
