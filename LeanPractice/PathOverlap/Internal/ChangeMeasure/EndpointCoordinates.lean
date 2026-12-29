module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointPairs
import Mathlib.Tactic

/-!
# Canonical relative coordinates of physical endpoint pairs

Both coordinates are the actual natural endpoint minus its physical block
start. The explicit Fin constructors retain positive entrance, all endpoint
reconstruction identities, the natural span and the final relative exit L.
-/

open scoped Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

public section

/-- Every physical endpoint tuple has canonical relative Fin coordinates,
with the same natural span, including equal endpoints and a single block. -/
theorem exists_endpoint_relative_coordinates (n : ℕ) (L : ℕ+)
    (ν : Fin (n + 1) → ℕ+) :
    let o := fun j => ((ν j).val - 1) * L.val
    let R := fun j => (ν j).val * L.val
    let P := fun j => if j = Fin.last n then
      (Finset.Icc (o j + 1) (R j)).image (fun a => (a, R j)) else
      ((Finset.Icc (o j + 1) (R j)) ×ˢ (Finset.Icc (o j + 1) (R j))).filter
        (fun v : ℕ × ℕ => v.1 ≤ v.2)
    ∀ x : (j : Fin (n + 1)) → ↥(P j),
      ∃ a b : Fin (n + 1) → Fin (L.val + 1),
        (∀ j, (a j).val = (x j).val.1 - o j ∧ (b j).val = (x j).val.2 - o j) ∧
        (∀ j, 1 ≤ (a j).val ∧ a j ≤ b j ∧
          o j + (a j).val = (x j).val.1 ∧ o j + (b j).val = (x j).val.2 ∧
          (b j).val - (a j).val = (x j).val.2 - (x j).val.1) ∧
        (b (Fin.last n)).val = L.val := by
  intro o R P x
  have he (j : Fin (n + 1)) : o j + L.val = R j :=
    positive_block_start_add_length (ν j) L
  have hb (j : Fin (n + 1)) : o j + 1 ≤ (x j).val.1 ∧
      (x j).val.1 ≤ (x j).val.2 ∧ (x j).val.2 ≤ o j + L.val := by
    have h := endpoint_family_bounds n L ν x j
    change o j + 1 ≤ (x j).val.1 ∧ (x j).val.1 ≤ (x j).val.2 ∧ (x j).val.2 ≤ R j at h
    exact ⟨h.1, h.2.1, h.2.2.trans_eq (he j).symm⟩
  let a (j : Fin (n + 1)) : Fin (L.val + 1) :=
    ⟨(x j).val.1 - o j, by
      have hp := hb j
      omega⟩
  let b (j : Fin (n + 1)) : Fin (L.val + 1) :=
    ⟨(x j).val.2 - o j, by
      have hp := hb j
      omega⟩
  refine ⟨a, b, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro j
    have hp := hb j
    change 1 ≤ (x j).val.1 - o j ∧
      (x j).val.1 - o j ≤ (x j).val.2 - o j ∧
      o j + ((x j).val.1 - o j) = (x j).val.1 ∧
      o j + ((x j).val.2 - o j) = (x j).val.2 ∧
      ((x j).val.2 - o j) - ((x j).val.1 - o j) = (x j).val.2 - (x j).val.1
    omega
  · have ht := endpoint_family_terminal_exit n L ν x
    change (x (Fin.last n)).val.2 = R (Fin.last n) at ht
    have hlen := he (Fin.last n)
    change (x (Fin.last n)).val.2 - o (Fin.last n) = L.val
    omega

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
