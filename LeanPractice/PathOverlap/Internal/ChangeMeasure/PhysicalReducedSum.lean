module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.TypedPatternReindexing
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.PhysicalTerminal
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.ReducedEndpointProducts
import Mathlib.Tactic

/-! Reindex the pointwise-reduced coarse weight by all entrance/exit times.
The original terminal mark, every incoming gap and empty interior are retained. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
public section

theorem physical_reduced_sum_eq_endpoint_internal (K : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (n : ℕ) (L : ℕ+) (ν : Fin (n + 1) → ℕ+) (hν : StrictMono ν) :
    let s := fun j => ((ν j).val - 1) * L.val
    let R := fun j => (ν j).val * L.val
    let S := fun j => (Finset.Icc (s j + 1) (R j)).powerset.filter Finset.Nonempty
    let P := fun j => if j = Fin.last n then
      (Finset.Icc (s j + 1) (R j)).image (fun a => (a, R j)) else
      ((Finset.Icc (s j + 1) (R j)) ×ˢ (Finset.Icc (s j + 1) (R j))).filter
        (fun v : ℕ × ℕ => v.1 ≤ v.2)
    (∑ A : (j : Fin (n + 1)) → ↥(S j),
      if R (Fin.last n) ∈ Finset.univ.biUnion (fun j => (A j).val) then
        ∏ j, K ((A j).val.min' (Finset.mem_filter.mp (A j).property).2 -
          (((Finset.univ.filter (fun i => i < j)).biUnion (fun i => (A i).val)).sup id)) *
            finiteChainWeight w ((A j).val.min' (Finset.mem_filter.mp (A j).property).2)
              ((A j).val.erase ((A j).val.min' (Finset.mem_filter.mp (A j).property).2))
      else 0) =
      ∑ x : (j : Fin (n + 1)) → ↥(P j),
        ∑ B : (j : Fin (n + 1)) → ↥((Finset.Ioo (x j).val.1 (x j).val.2).powerset),
          ∏ j, K ((x j).val.1 - (if j.val = 0 then 0 else (x ⟨j.val - 1, by omega⟩).val.2)) *
            (if (x j).val.1 = (x j).val.2 then 1 else
              finiteChainWeight w (x j).val.1 (insert (x j).val.2 (B j).val)) := by
  intro s R S P
  let F (A : (j : Fin (n + 1)) → ↥(S j)) : ℝ :=
    ∏ j, K ((A j).val.min' (Finset.mem_filter.mp (A j).property).2 -
      (((Finset.univ.filter (fun i => i < j)).biUnion (fun i => (A i).val)).sup id)) *
        finiteChainWeight w ((A j).val.min' (Finset.mem_filter.mp (A j).property).2)
          ((A j).val.erase ((A j).val.min' (Finset.mem_filter.mp (A j).property).2))
  obtain ⟨E, hE, hsum⟩ := exists_pattern_family_reindex (fun j => s j + 1) R
    (fun j => j = Fin.last n)
  have hterminal (A : (j : Fin (n + 1)) → ↥(S j)) :
      R (Fin.last n) ∈ Finset.univ.biUnion (fun j => (A j).val) ↔
        ∀ j, if j = Fin.last n then R j ∈ (A j).val else True :=
    physical_terminal_mem_iff L ν hν (fun j => (A j).val)
      (fun j => Finset.mem_powerset.mp (Finset.mem_filter.mp (A j).property).1)
  calc
    _ = ∑ A : (j : Fin (n + 1)) → ↥(S j),
        if ∀ j, (if j = Fin.last n then R j ∈ (A j).val else True) then F A else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      change (if R (Fin.last n) ∈ Finset.univ.biUnion (fun j => (A j).val)
        then F A else 0) = _
      by_cases ht : R (Fin.last n) ∈ Finset.univ.biUnion (fun j => (A j).val)
      · rw [ite_eq_left ht, ite_eq_left ((hterminal A).mp ht)]
      · rw [ite_eq_right ht, ite_eq_right (fun h => ht ((hterminal A).mpr h))]
    _ = ∑ x : (j : Fin (n + 1)) → ↥(P j),
        ∑ B : (j : Fin (n + 1)) → ↥((Finset.Ioo (x j).val.1 (x j).val.2).powerset),
          F (E ⟨x, B⟩) := by
      convert hsum F using 1
      apply Finset.sum_congr rfl
      intro A _
      split_ifs <;> rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro B _
      have hprops := inserted_endpoint_block_properties n L ν x B
      let A : (j : Fin (n + 1)) → ↥(S j) := fun j =>
        ⟨insert (x j).val.1 (insert (x j).val.2 (B j).val),
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hprops j).1,
            Finset.insert_nonempty _ _⟩⟩
      have heq : E ⟨x, B⟩ = A := by
        funext j
        apply Subtype.ext
        exact hE ⟨x, B⟩ j
      rw [heq]
      exact inserted_endpoint_reduced_product K w n L ν hν x B

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
