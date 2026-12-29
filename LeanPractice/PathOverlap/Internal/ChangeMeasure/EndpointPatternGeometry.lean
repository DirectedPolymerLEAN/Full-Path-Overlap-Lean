module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointPairs
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.PatternEndpointBounds
import Mathlib.Tactic

/-! Increasing physical block labels give strict ordering of all their marks.
Inserting the two endpoints and an open interior recovers their exact extrema. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem physical_block_right_le_start {n : ℕ} (L : ℕ+)
    (ν : Fin (n + 1) → ℕ+) (hν : StrictMono ν)
    (i j : Fin (n + 1)) (hij : i < j) :
    (ν i).val * L.val ≤ ((ν j).val - 1) * L.val := by
  have hlabels : (ν i).val < (ν j).val := hν hij
  exact Nat.mul_le_mul_right L.val (by omega)

theorem physical_patterns_strictly_ordered {n : ℕ} (L : ℕ+)
    (ν : Fin (n + 1) → ℕ+) (hν : StrictMono ν)
    (A : Fin (n + 1) → Finset ℕ)
    (hA : ∀ j, A j ⊆ Finset.Icc (((ν j).val - 1) * L.val + 1) ((ν j).val * L.val)) :
    ∀ i j, i < j → ∀ a ∈ A i, ∀ b ∈ A j, a < b := by
  intro i j hij a ha b hb
  have hai := (Finset.mem_Icc.mp (hA i ha)).2
  have hbj := (Finset.mem_Icc.mp (hA j hb)).1
  have hcross := physical_block_right_le_start L ν hν i j hij
  omega

theorem inserted_endpoints_sup (a b : ℕ) (B : Finset ℕ)
    (hab : a ≤ b) (hB : B ⊆ Finset.Ioo a b) :
    (insert a (insert b B)).sup id = b := by
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hab
    · rcases Finset.mem_insert.mp hk with rfl | hk
      · exact le_rfl
      · exact (Finset.mem_Ioo.mp (hB hk)).2.le
  · exact Finset.le_sup (f := id) (Finset.mem_insert_of_mem (Finset.mem_insert_self b B))

theorem inserted_endpoint_block_properties (n : ℕ) (L : ℕ+)
    (ν : Fin (n + 1) → ℕ+) :
    let s := fun j => ((ν j).val - 1) * L.val
    let R := fun j => (ν j).val * L.val
    let P := fun j => if j = Fin.last n then
      (Finset.Icc (s j + 1) (R j)).image (fun a => (a, R j)) else
      ((Finset.Icc (s j + 1) (R j)) ×ˢ (Finset.Icc (s j + 1) (R j))).filter
        (fun v : ℕ × ℕ => v.1 ≤ v.2)
    ∀ x : (j : Fin (n + 1)) → ↥(P j),
    ∀ B : (j : Fin (n + 1)) → ↥((Finset.Ioo (x j).val.1 (x j).val.2).powerset),
    ∀ j, let A := insert (x j).val.1 (insert (x j).val.2 (B j).val)
      let hA : A.Nonempty := Finset.insert_nonempty _ _
      A ⊆ Finset.Icc (s j + 1) (R j) ∧ A.min' hA = (x j).val.1 ∧
        A.max' hA = (x j).val.2 ∧ A.sup id = (x j).val.2 := by
  intro s R P x B j A hA
  have hx := endpoint_family_bounds n L ν x j
  have hB := Finset.mem_powerset.mp (B j).property
  have hc := insert_endpoints_min_max_erase (x j).val.1 (x j).val.2 (B j).val hx.2.1 hB
  exact ⟨insert_endpoints_subset_Icc (B j).val hx.1 hx.2.1 hx.2.2 hB,
    hc.1, hc.2.1, inserted_endpoints_sup _ _ _ hx.2.1 hB⟩

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
