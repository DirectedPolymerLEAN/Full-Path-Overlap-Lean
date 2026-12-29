module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointPatternGeometry
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.OrderedBlockProducts
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FirstLastChains
import Mathlib.Tactic

/-! The literal global chain is a product over its ordered endpoint pairs and
strict internal patterns. Every incoming crossing factor remains present. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
public section

theorem inserted_endpoint_chain_product (w : ℕ → ℕ → ℝ) (n : ℕ) (L : ℕ+)
    (ν : Fin (n + 1) → ℕ+) (hν : StrictMono ν) :
    let s := fun j => ((ν j).val - 1) * L.val
    let R := fun j => (ν j).val * L.val
    let P := fun j => if j = Fin.last n then
      (Finset.Icc (s j + 1) (R j)).image (fun a => (a, R j)) else
      ((Finset.Icc (s j + 1) (R j)) ×ˢ (Finset.Icc (s j + 1) (R j))).filter
        (fun v : ℕ × ℕ => v.1 ≤ v.2)
    ∀ x : (j : Fin (n + 1)) → ↥(P j),
    ∀ B : (j : Fin (n + 1)) → ↥((Finset.Ioo (x j).val.1 (x j).val.2).powerset),
      finiteChainWeight w 0 (Finset.univ.biUnion
        (fun j => insert (x j).val.1 (insert (x j).val.2 (B j).val))) =
      ∏ j, w (if j.val = 0 then 0 else (x ⟨j.val - 1, by omega⟩).val.2) (x j).val.1 *
        (if (x j).val.1 = (x j).val.2 then 1 else
          finiteChainWeight w (x j).val.1 (insert (x j).val.2 (B j).val)) := by
  intro s R P x B
  let A := fun j => insert (x j).val.1 (insert (x j).val.2 (B j).val)
  have hA (j : Fin (n + 1)) : (A j).Nonempty := Finset.insert_nonempty _ _
  have hprops := inserted_endpoint_block_properties n L ν x B
  have horder : ∀ i j, i < j → ∀ a ∈ A i, ∀ b ∈ A j, a < b :=
    physical_patterns_strictly_ordered L ν hν A (fun j => (hprops j).1)
  change finiteChainWeight w 0 (Finset.univ.biUnion A) = _
  rw [finiteChainWeight_ordered_fin_blocks w A hA horder]
  apply Finset.prod_congr rfl
  intro j _
  have hmin : (A j).min' (hA j) = (x j).val.1 := (hprops j).2.1
  have hsup (i : Fin (n + 1)) : (A i).sup id = (x i).val.2 := (hprops i).2.2.2
  have hprev :
      (if j.val = 0 then 0 else (A ⟨j.val - 1, by omega⟩).sup id) =
        (if j.val = 0 then 0 else (x ⟨j.val - 1, by omega⟩).val.2) := by
    by_cases hj : j.val = 0
    · simp only [hj, ite_true]
    · simp only [hj, ite_false, hsup]
  have hp : (if j.val = 0 then 0 else (x ⟨j.val - 1, by omega⟩).val.2) ≤ (x j).val.1 := by
    rw [← hprev, ← hmin]
    exact ordered_block_previous_le_min A hA horder j
  rw [hprev]
  exact finiteChainWeight_first_last w _ _ _ hp (endpoint_family_bounds n L ν x j).2.1
    (B j).val (Finset.mem_powerset.mp (B j).property)

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
