module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointPatternGeometry
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.OrderedBlockPredecessors
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FirstLastChains
import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingChains
import Mathlib.Tactic

/-! The pointwise-reduced weight has an incoming renewal gap at each first
mark and the unchanged internal transition chain after that first mark. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
open LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem remaining_chain_eq_internal (w : ℕ → ℕ → ℝ) (a b : ℕ) (B : Finset ℕ)
    (hB : B ⊆ Finset.Ioo a b) :
    finiteChainWeight w a ((insert a (insert b B)).erase a) =
      if a = b then 1 else finiteChainWeight w a (insert b B) := by
  by_cases heq : a = b
  · subst b
    have hBe : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun k hk => by
      have h := Finset.mem_Ioo.mp (hB hk)
      omega)
    simp only [hBe, Finset.insert_empty, Finset.insert_eq_of_mem (Finset.mem_singleton_self a),
      Finset.erase_singleton, finiteChainWeight_empty, ite_true]
  · have haB : a ∉ B := fun h => (lt_irrefl a) (Finset.mem_Ioo.mp (hB h)).1
    have ha : a ∉ insert b B := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨heq, haB⟩
    rw [Finset.erase_insert ha, ite_eq_right heq]

theorem inserted_endpoint_reduced_product (K : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (n : ℕ) (L : ℕ+) (ν : Fin (n + 1) → ℕ+) (hν : StrictMono ν) :
    let s := fun j => ((ν j).val - 1) * L.val
    let R := fun j => (ν j).val * L.val
    let P := fun j => if j = Fin.last n then
      (Finset.Icc (s j + 1) (R j)).image (fun a => (a, R j)) else
      ((Finset.Icc (s j + 1) (R j)) ×ˢ (Finset.Icc (s j + 1) (R j))).filter
        (fun v : ℕ × ℕ => v.1 ≤ v.2)
    ∀ x : (j : Fin (n + 1)) → ↥(P j),
    ∀ B : (j : Fin (n + 1)) → ↥((Finset.Ioo (x j).val.1 (x j).val.2).powerset),
      let A := fun j => insert (x j).val.1 (insert (x j).val.2 (B j).val)
      let hA : ∀ j, (A j).Nonempty := fun j => Finset.insert_nonempty _ _
      (∏ j, K ((A j).min' (hA j) -
        (((Finset.univ.filter (fun i => i < j)).biUnion A).sup id)) *
          finiteChainWeight w ((A j).min' (hA j)) ((A j).erase ((A j).min' (hA j)))) =
      ∏ j, K ((x j).val.1 - (if j.val = 0 then 0 else (x ⟨j.val - 1, by omega⟩).val.2)) *
        (if (x j).val.1 = (x j).val.2 then 1 else
          finiteChainWeight w (x j).val.1 (insert (x j).val.2 (B j).val)) := by
  intro s R P x B A hA
  have hprops := inserted_endpoint_block_properties n L ν x B
  have horder : ∀ i j, i < j → ∀ a ∈ A i, ∀ b ∈ A j, a < b :=
    physical_patterns_strictly_ordered L ν hν A (fun j => (hprops j).1)
  apply Finset.prod_congr rfl
  intro j _
  have hmin : (A j).min' (hA j) = (x j).val.1 := (hprops j).2.1
  have hsup (i : Fin (n + 1)) : (A i).sup id = (x i).val.2 := (hprops i).2.2.2
  rw [hmin, ordered_block_previous_sup A hA horder j]
  have hprev :
      (if j.val = 0 then 0 else (A ⟨j.val - 1, by omega⟩).sup id) =
        (if j.val = 0 then 0 else (x ⟨j.val - 1, by omega⟩).val.2) := by
    by_cases hj : j.val = 0
    · simp only [hj, ite_true]
    · simp only [hj, ite_false, hsup]
  rw [hprev]
  apply congrArg (fun t : ℝ => K ((x j).val.1 -
    (if j.val = 0 then 0 else (x ⟨j.val - 1, by omega⟩).val.2)) * t)
  exact remaining_chain_eq_internal w _ _ _ (Finset.mem_powerset.mp (B j).property)

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
