module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.CoarsePointwise
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.PhysicalReducedSum
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.OrderedPatternReindexing
import Mathlib.Tactic

/-!
# Closed deterministic coarse reduction to entrance/exit tuples

The same uniform constant from CoarsePointwise precedes all block parameters.
Order-preserving family transport and PhysicalReducedSum retain the original
terminal event, every incoming gap and the unit piece at equal endpoints.
-/

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

open LeanPractice.PathOverlap.Internal.RenewalComparison
open LeanPractice.PathOverlap.Providers

public section

/-- One positive constant bounds the actual coarse partition by its exact
endpoint/internal-pattern reduction for every increasing visited-label enumeration. -/
theorem exists_coarse_partition_endpoint_reduction :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (m L : ℕ+) (I : Finset ℕ+), I ⊆ Finset.Icc 1 m → m ∈ I →
      ∀ (n : ℕ) (e : Fin (n + 1) ≃o ↥I) (path : WalkSteps 3 (m.val * L.val)),
      let ν := fun j => (e j).val
      let offset := fun j => ((ν j).val - 1) * L.val
      let R := fun j => (ν j).val * L.val
      let P := fun j => if j = Fin.last n then
        (Finset.Icc (offset j + 1) (R j)).image (fun a => (a, R j)) else
        ((Finset.Icc (offset j + 1) (R j)) ×ˢ (Finset.Icc (offset j + 1) (R j))).filter
          (fun v : ℕ × ℕ => v.1 ≤ v.2)
      let y : ℕ → LatticeSite 3 := fun k r => ∑ j : Fin (m.val * L.val),
        if j.val < k ∧ (path j).1 = r then (if (path j).2 then (1 : ℤ) else -1) else 0
      let w : ℕ → ℕ → ℝ := fun i j =>
        simpleWalkTransitionProbability (by decide : 0 < 3) (j - i) (y j - y i) /
          (walkCollisionGreenFunction (by decide : 0 < 3)).toReal
      walkPinningCoarsePartitionFunction (by decide : 0 < 3) (by decide : 3 ≤ 3)
        (1 + 1 / (L : ℝ)) L path I ≤
        C0 ^ I.card * ∑ x : (j : Fin (n + 1)) → ↥(P j),
          ∑ B : (j : Fin (n + 1)) → ↥((Finset.Ioo (x j).val.1 (x j).val.2).powerset),
            ∏ j, threeDimensionalRenewalGap
              ((x j).val.1 - (if j.val = 0 then 0 else (x ⟨j.val - 1, by omega⟩).val.2)) *
              (if (x j).val.1 = (x j).val.2 then 1 else
                finiteChainWeight w (x j).val.1 (insert (x j).val.2 (B j).val)) := by
  obtain ⟨C0, hC0, hpoint⟩ := exists_coarse_partition_pointwise_reduction
  refine ⟨C0, hC0, ?_⟩
  intro m L I hI hm n e path ν offset R P y w
  let J := I.map (Function.Embedding.subtype _)
  let C := fun j : ↥J => Finset.Icc ((j.val - 1) * L.val + 1) (j.val * L.val)
  obtain ⟨g, hg, _hginv, _hgcard⟩ := exists_positive_natural_block_order_equiv I
  let f : Fin (n + 1) ≃o ↥J := e.trans g
  have hf (j : Fin (n + 1)) : (f j).val = (ν j).val := by
    change (g (e j)).val = (e j).val.val
    exact hg (e j)
  have hν : StrictMono ν := by
    intro i j hij
    exact e.strictMono hij
  have hlast : ν (Fin.last n) = m := physical_block_orderIso_last_eq I m hI hm n e
  let T (ξ : Fin (n + 1) → ℕ) : ℝ :=
    ∑ A : (j : Fin (n + 1)) →
        ↥((Finset.Icc ((ξ j - 1) * L.val + 1) (ξ j * L.val)).powerset.filter Finset.Nonempty),
      if m.val * L.val ∈ Finset.univ.biUnion (fun j => (A j).val) then
        ∏ j, threeDimensionalRenewalGap
          ((A j).val.min' (Finset.mem_filter.mp (A j).property).2 -
            (((Finset.univ.filter (fun i => i < j)).biUnion (fun i => (A i).val)).sup id)) *
          finiteChainWeight w ((A j).val.min' (Finset.mem_filter.mp (A j).property).2)
            ((A j).val.erase ((A j).val.min' (Finset.mem_filter.mp (A j).property).2))
      else 0
  have ht : T (fun j => (f j).val) = T (fun j => (ν j).val) := congrArg T (funext hf)
  have hsource := hpoint m L I hI path
  have hreindex := reduced_pattern_sum_orderIso C f threeDimensionalRenewalGap w (m.val * L.val)
  dsimp only at hreindex
  change _ = T (fun j => (f j).val) at hreindex
  have hphysical := physical_reduced_sum_eq_endpoint_internal
    threeDimensionalRenewalGap w n L ν hν
  dsimp only at hphysical
  simp only [hlast] at hphysical
  change T (fun j => (ν j).val) = _ at hphysical
  have heq := hreindex.trans (ht.trans hphysical)
  change walkPinningCoarsePartitionFunction (by decide : 0 < 3) (by decide : 3 ≤ 3)
    (1 + 1 / (L : ℝ)) L path I ≤ _ at hsource
  exact hsource.trans_eq (congrArg (fun t : ℝ => C0 ^ I.card * t) heq)

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
