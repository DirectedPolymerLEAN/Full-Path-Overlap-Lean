module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Interval
import Mathlib.Tactic

/-!
# Canonical increasing enumeration of physical visited block labels

The enumeration is precisely Mathlib's orderIsoOfFin, including a singleton
visited set and a first visited label greater than one. The positive-to-natural
label conversion below uses literal forward/inverse maps, without a choice.
-/

open scoped Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

public section

/-- Enumerate the selected positive block labels canonically in increasing
order. The last selected label is the supplied terminal block m. -/
theorem exists_physical_block_enumeration (I : Finset ℕ+) (m : ℕ+)
    (hI : I ⊆ Finset.Icc 1 m) (hm : m ∈ I) :
    ∃ (n : ℕ) (e : Fin (n + 1) ≃o ↥I),
      n + 1 = I.card ∧ n = I.card - 1 ∧
      (∀ hc : I.card = n + 1, e = I.orderIsoOfFin hc) ∧
      StrictMono (fun j => (e j).val.val) ∧
      (∀ j, (e j).val ∈ Finset.Icc 1 m) ∧ (e (Fin.last n)).val = m := by
  have hn : I.Nonempty := ⟨m, hm⟩
  have hp : 0 < I.card := Finset.card_pos.mpr hn
  let n := I.card - 1
  have hc : I.card = n + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ I.card)).symm
  let e : Fin (n + 1) ≃o ↥I := I.orderIsoOfFin hc
  refine ⟨n, e, hc.symm, rfl, ?_, ?_, ?_, ?_⟩
  · intro _hc
    rfl
  · intro i j hij
    exact e.strictMono hij
  · intro j
    exact hI (e j).property
  · have hmax : I.max' hn = m :=
      (Finset.max'_eq_iff I hn m).mpr ⟨hm, fun j hj => (Finset.mem_Icc.mp (hI hj)).2⟩
    have hlast := Finset.orderEmbOfFin_last hc (Nat.succ_pos n)
    change I.orderEmbOfFin hc (Fin.last n) = m
    have hi : (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) (Nat.succ_pos 0)⟩ : Fin (n + 1)) =
        Fin.last n := Fin.ext (by simp only [Nat.add_sub_cancel, Fin.val_last])
    rw [hi, hmax] at hlast
    exact hlast

/-- Passing from selected positive labels to their natural values is an
explicit order equivalence; neither direction changes a label or its count. -/
theorem exists_positive_natural_block_order_equiv (I : Finset ℕ+) :
    let J := I.map (Function.Embedding.subtype _)
    ∃ e : ↥I ≃o ↥J,
      (∀ j, (e j).val = j.val.val) ∧
      (∀ k, (e.symm k).val.val = k.val) ∧ J.card = I.card := by
  intro J
  let f (j : ↥I) : ↥J :=
    ⟨j.val.val, Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩
  let g (k : ↥J) : ↥I := by
    have hp : 0 < k.val := by
      obtain ⟨j, _hj, he⟩ := Finset.mem_map.mp k.property
      exact he ▸ j.property
    refine ⟨⟨k.val, hp⟩, ?_⟩
    obtain ⟨j, hj, he⟩ := Finset.mem_map.mp k.property
    have heq : (⟨k.val, hp⟩ : ℕ+) = j := Subtype.ext he.symm
    exact heq ▸ hj
  let e : ↥I ≃o ↥J :=
    { toEquiv :=
        { toFun := f
          invFun := g
          left_inv := fun j => Subtype.ext (Subtype.ext rfl)
          right_inv := fun k => Subtype.ext rfl }
      map_rel_iff' := by intro a b; rfl }
  exact ⟨e, fun _ => rfl, fun _ => rfl, Finset.card_map _⟩

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
