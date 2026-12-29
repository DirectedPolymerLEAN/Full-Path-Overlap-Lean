module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.UnionReindexing
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.CoarseBlockPatterns
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.PhysicalEndpointMass
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.ActualRenewalBounds
import Mathlib.Tactic

/-! The original renewal block probability is exactly the coupled endpoint
weight, for every increasing enumeration of the visited physical blocks. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
open LeanPractice.PathOverlap.Providers
public section

theorem renewal_block_probability_eq_endpoint_mass (m L : ℕ+) (I : Finset ℕ+)
    (hI : I ⊆ Finset.Icc 1 m) (hm : m ∈ I) (n : ℕ) (e : Fin (n + 1) ≃o ↥I) :
    let ν := fun j => (e j).val
    let s := fun j => ((ν j).val - 1) * L.val
    let R := fun j => (ν j).val * L.val
    let P := fun j => if j = Fin.last n then
      (Finset.Icc (s j + 1) (R j)).image (fun a => (a, R j)) else
      ((Finset.Icc (s j + 1) (R j)) ×ˢ (Finset.Icc (s j + 1) (R j))).filter
        (fun v : ℕ × ℕ => v.1 ≤ v.2)
    walkPinningRenewalBlockProbability (by decide : 0 < 3) (by decide : 3 ≤ 3)
      (m.val * L.val) L I =
      ∑ x : (j : Fin (n + 1)) → ↥(P j),
        ∏ j, threeDimensionalRenewalGap
          ((x j).val.1 - (if j.val = 0 then 0 else (x ⟨j.val - 1, by omega⟩).val.2)) *
          DirectedPolymer.renewalMassFunction (fun _ g => threeDimensionalRenewalGap g.val)
            0 ((x j).val.2 - (x j).val.1) (Nat.zero_le _) := by
  intro ν s R P
  let J := I.map (Function.Embedding.subtype _)
  obtain ⟨eN, heN, _hinv, _hcard⟩ := exists_positive_natural_block_order_equiv I
  let f : Fin (n + 1) ≃ ↥J := e.toEquiv.trans eN.toEquiv
  let S := fun j : J => (Finset.Icc ((j.val - 1) * L.val + 1) (j.val * L.val)).powerset.filter Finset.Nonempty
  let T := fun j : Fin (n + 1) => (Finset.Icc (s j + 1) (R j)).powerset.filter Finset.Nonempty
  have hST (j : Fin (n + 1)) : S (f j) = T j := by
    have hval : (f j).val = (ν j).val := heN (e j)
    change (Finset.Icc (((f j).val - 1) * L.val + 1) ((f j).val * L.val)).powerset.filter Finset.Nonempty =
      (Finset.Icc (((ν j).val - 1) * L.val + 1) ((ν j).val * L.val)).powerset.filter Finset.Nonempty
    rw [hval]
  have hlast : ν (Fin.last n) = m := by
    apply le_antisymm
    · exact (Finset.mem_Icc.mp (hI (e (Fin.last n)).property)).2
    · have h := e.monotone (Fin.le_last (e.symm ⟨m, hm⟩))
      rw [e.apply_symm_apply] at h
      exact h
  have hN : m.val * L.val = (ν (Fin.last n)).val * L.val :=
    congrArg (fun q : ℕ+ => q.val * L.val) hlast.symm
  have hν : StrictMono ν := e.strictMono
  have hfirst := renewal_block_probability_eq_block_patterns
    (by decide : 0 < 3) (by decide : 3 ≤ 3) m L I hI
  have hreindex := sum_pattern_unions_reindex S T f hST
    (fun A => if m.val * L.val ∈ A then
      finiteChainWeight (fun i j => threeDimensionalRenewalGap (j - i)) 0 A else 0)
  have hmass := physical_pattern_sum_eq_endpoint_mass threeDimensionalRenewalGap n L ν hν
  dsimp only at hmass hfirst
  apply hfirst.trans
  apply hreindex.trans
  simpa only [← hN] using hmass

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
