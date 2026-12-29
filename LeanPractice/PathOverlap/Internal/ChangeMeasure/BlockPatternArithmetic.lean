module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega

/-! Positive physical times in one-based blocks, with no k versus k+1 shift. -/
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem physical_block_mem_iff_label (L : ℕ+) (j k : ℕ) (hk : 0<k) :
    k∈Finset.Icc ((j-1)*L.val+1) (j*L.val) ↔ (k-1)/L.val+1=j := by
  rw [Finset.mem_Icc]
  constructor
  · rintro ⟨hlo,hhi⟩
    have hlo' : j-1≤(k-1)/L.val := (Nat.le_div_iff_mul_le L.pos).mpr (by omega)
    have hhi' : (k-1)/L.val<j := (Nat.div_lt_iff_lt_mul L.pos).mpr (by omega)
    omega
  · intro h
    have hdivlo : j-1≤(k-1)/L.val := by rw [← h, Nat.add_sub_cancel]
    have hdivhi : (k-1)/L.val<j := by
      rw [← h]
      exact Nat.lt_succ_self _
    have hlo' : (j-1)*L.val≤k-1 := (Nat.le_div_iff_mul_le L.pos).mp hdivlo
    have hhi' : k-1<j*L.val := (Nat.div_lt_iff_lt_mul L.pos).mp hdivhi
    exact ⟨by omega,by omega⟩

theorem physical_block_eq_fibre (m j : ℕ) (L : ℕ+) (hjm : j≤m) :
    Finset.Icc ((j-1)*L.val+1) (j*L.val) =
      (Finset.Icc 1 (m*L.val)).filter (fun k => (k-1)/L.val+1=j) := by
  ext k
  constructor
  · intro hk
    have hbounds := Finset.mem_Icc.mp hk
    have hkpos : 0<k := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hkpos,hbounds.2.trans (Nat.mul_le_mul_right L.val hjm)⟩,
      (physical_block_mem_iff_label L j k hkpos).mp hk⟩
  · intro hk
    obtain ⟨hkS,hlabel⟩ := Finset.mem_filter.mp hk
    exact (physical_block_mem_iff_label L j k (Finset.mem_Icc.mp hkS).1).mpr hlabel

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
