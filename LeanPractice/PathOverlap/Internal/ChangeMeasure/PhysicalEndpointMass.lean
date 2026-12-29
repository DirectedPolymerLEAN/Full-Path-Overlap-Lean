module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.TerminalPatterns
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.PatternTupleSums
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointChains
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.InternalMassProduct
import Mathlib.Tactic

/-! Exact joint endpoint expression for the renewal weight of a family of
visited physical blocks, with the final mark fixed at the full horizon. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
public section

theorem physical_pattern_sum_eq_endpoint_mass (K : ℕ → ℝ) (n : ℕ) (L : ℕ+)
    (ν : Fin (n + 1) → ℕ+) (hν : StrictMono ν) :
    let s := fun j => ((ν j).val - 1) * L.val
    let R := fun j => (ν j).val * L.val
    let S := fun j => (Finset.Icc (s j + 1) (R j)).powerset.filter Finset.Nonempty
    let P := fun j => if j = Fin.last n then
      (Finset.Icc (s j + 1) (R j)).image (fun a => (a, R j)) else
      ((Finset.Icc (s j + 1) (R j)) ×ˢ (Finset.Icc (s j + 1) (R j))).filter
        (fun v : ℕ × ℕ => v.1 ≤ v.2)
    (∑ A : (j : Fin (n + 1)) → ↥(S j),
      if R (Fin.last n) ∈ Finset.univ.biUnion (fun j => (A j).val) then
        finiteChainWeight (fun i j => K (j - i)) 0
          (Finset.univ.biUnion (fun j => (A j).val)) else 0) =
      ∑ x : (j : Fin (n + 1)) → ↥(P j),
        ∏ j, K ((x j).val.1 - (if j.val = 0 then 0 else (x ⟨j.val - 1, by omega⟩).val.2)) *
          DirectedPolymer.renewalMassFunction (fun _ g => K g.val)
            0 ((x j).val.2 - (x j).val.1) (Nat.zero_le _) := by
  intro s R S P
  let T := fun j => (Finset.Icc (s j + 1) (R j)).powerset.filter
    (fun A => A.Nonempty ∧ (if j = Fin.last n then R j ∈ A else True))
  have hbefore : ∀ i, i ≠ Fin.last n → ∀ A ∈ S i, R (Fin.last n) ∉ A := by
    intro i hi A hA hterminal
    have hi' : i < Fin.last n := lt_of_le_of_ne (Fin.le_last i) hi
    have hlabels : (ν i).val < (ν (Fin.last n)).val := hν hi'
    have hright : R i < R (Fin.last n) := Nat.mul_lt_mul_of_pos_right hlabels L.pos
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    exact (not_le_of_gt hright) (Finset.mem_Icc.mp (hsub hterminal)).2
  have hfilter (j : Fin (n + 1)) :
      (S j).filter (fun A => if j = Fin.last n then R (Fin.last n) ∈ A else True) = T j := by
    ext A
    simp only [S, T, Finset.mem_filter]
    by_cases hj : j = Fin.last n
    · subst j
      simp only [ite_true, and_assoc]
    · simp only [hj, ite_false, and_true]
  have hgroup := sum_pattern_families_with_terminal S (Fin.last n) (R (Fin.last n))
    hbefore (fun A => finiteChainWeight (fun i j => K (j - i)) 0 (Finset.univ.biUnion A))
  have hfilterfun :
      (fun j => (S j).filter (fun A => if j = Fin.last n then R (Fin.last n) ∈ A else True)) = T :=
    funext hfilter
  have hgroup' :
      (∑ A : (j : Fin (n + 1)) → ↥(S j),
        if R (Fin.last n) ∈ Finset.univ.biUnion (fun j => (A j).val) then
          finiteChainWeight (fun i j => K (j - i)) 0
            (Finset.univ.biUnion (fun j => (A j).val)) else 0) =
      ∑ A : (j : Fin (n + 1)) → ↥(T j),
        finiteChainWeight (fun i j => K (j - i)) 0 (Finset.univ.biUnion (fun j => (A j).val)) := by
    rw [← hfilterfun]
    exact hgroup
  rw [hgroup']
  have htuples := sum_interval_patterns_by_endpoint_tuples (fun j => s j + 1) R
    (fun j => j = Fin.last n)
    (fun A => finiteChainWeight (fun i j => K (j - i)) 0 (Finset.univ.biUnion A))
  rw [htuples]
  apply Finset.sum_congr rfl
  intro x _
  have heach (B : (j : Fin (n + 1)) → ↥((Finset.Ioo (x j).val.1 (x j).val.2).powerset)) :=
    inserted_endpoint_chain_product (fun i j => K (j - i)) n L ν hν x B
  simp_rw [heach]
  exact sum_internal_products_eq_mass_product K (fun j => (x j).val.1)
    (fun j => (x j).val.2) (fun j => (endpoint_family_bounds n L ν x j).2.1)
    (fun j => K ((x j).val.1 - (if j.val = 0 then 0 else (x ⟨j.val - 1, by omega⟩).val.2)))

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
