module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointPairs
import Lean.Elab.Tactic.Omega

/-! Exterior times for strictly increasing physical block labels. The first
incoming time is zero; the final block has no outgoing exterior factor. -/
open scoped Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem positive_blocks_ordered (L a b : ℕ+) (hab : a<b) :
    a.val*L.val≤(b.val-1)*L.val := by
  apply Nat.mul_le_mul_right
  change a.val<b.val at hab
  omega

theorem ordered_endpoint_interior_exteriors (n : ℕ) (L : ℕ+)
    (ν : Fin (n+1)→ℕ+) (hν : StrictMono ν) (a b : Fin (n+1)→ℕ)
    (hB : ∀j,((ν j).val-1)*L.val+1≤a j ∧ a j≤b j ∧ b j≤(ν j).val*L.val)
    (i : Fin n) :
    let p := if i.val=0 then 0 else b ⟨i.val-1,by have hi:=i.isLt; omega⟩
    p≤((ν i.castSucc).val-1)*L.val ∧
      ((ν i.castSucc).val-1)*L.val+L.val+1≤a i.succ ∧
      p<a i.castSucc ∧ b i.castSucc<a i.succ ∧
      0<a i.castSucc-p ∧ 0<a i.succ-b i.castSucc := by
  dsimp only
  have hp : (if i.val=0 then 0 else b ⟨i.val-1,by have hi:=i.isLt; omega⟩)≤
      ((ν i.castSucc).val-1)*L.val := by
    by_cases h0 : i.val=0
    · rw [ite_eq_left h0]
      exact Nat.zero_le _
    · rw [ite_eq_right h0]
      let j : Fin (n+1) := ⟨i.val-1,by have hi:=i.isLt; omega⟩
      have hj : j<i.castSucc := by
        change i.val-1<i.val
        omega
      exact (hB j).2.2.trans (positive_blocks_ordered L (ν j) (ν i.castSucc) (hν hj))
  have hi : i.castSucc<i.succ := by
    change i.val<i.val+1
    omega
  have hnext:=positive_blocks_ordered L (ν i.castSucc) (ν i.succ) (hν hi)
  have he:=positive_block_start_add_length (ν i.castSucc) L
  have hcurrent:=hB i.castSucc
  have hsucc:=hB i.succ
  exact ⟨hp,by omega,by omega,by omega,by omega,by omega⟩

theorem ordered_endpoint_terminal_exterior (n : ℕ) (L : ℕ+)
    (ν : Fin (n+1)→ℕ+) (hν : StrictMono ν) (a b : Fin (n+1)→ℕ)
    (hB : ∀j,((ν j).val-1)*L.val+1≤a j ∧ a j≤b j ∧ b j≤(ν j).val*L.val) :
    let p := if n=0 then 0 else b ⟨n-1,by omega⟩
    p≤((ν (Fin.last n)).val-1)*L.val ∧
      p<a (Fin.last n) ∧ 0<a (Fin.last n)-p := by
  dsimp only
  have hp : (if n=0 then 0 else b ⟨n-1,by omega⟩)≤
      ((ν (Fin.last n)).val-1)*L.val := by
    by_cases h0 : n=0
    · rw [ite_eq_left h0]
      exact Nat.zero_le _
    · rw [ite_eq_right h0]
      let j : Fin (n+1) := ⟨n-1,by omega⟩
      have hj : j<Fin.last n := by
        change n-1<n
        omega
      exact (hB j).2.2.trans (positive_blocks_ordered L (ν j) (ν (Fin.last n)) (hν hj))
  have hlast:=hB (Fin.last n)
  exact ⟨hp,by omega,by omega⟩

theorem endpoint_family_interior_exteriors (n : ℕ) (L : ℕ+)
    (ν : Fin (n+1)→ℕ+) (hν : StrictMono ν) :
    let s := fun j=>((ν j).val-1)*L.val
    let R := fun j=>(ν j).val*L.val
    let P := fun j=>if j=Fin.last n then (Finset.Icc (s j+1) (R j)).image (fun a=>(a,R j)) else
      ((Finset.Icc (s j+1) (R j))×ˢ(Finset.Icc (s j+1) (R j))).filter (fun v:ℕ×ℕ=>v.1≤v.2)
    ∀ x:(j:Fin (n+1))→↥(P j), ∀ i:Fin n,
      let p := if i.val=0 then 0 else (x ⟨i.val-1,by have hi:=i.isLt; omega⟩).val.2
      let q := (x i.succ).val.1
      p≤s i.castSucc ∧ s i.castSucc+L.val+1≤q ∧
        p<(x i.castSucc).val.1 ∧ (x i.castSucc).val.2<q ∧
        0<(x i.castSucc).val.1-p ∧ 0<q-(x i.castSucc).val.2 := by
  dsimp only
  intro x i
  exact ordered_endpoint_interior_exteriors n L ν hν
    (fun j=>(x j).val.1) (fun j=>(x j).val.2) (endpoint_family_bounds n L ν x) i

theorem endpoint_family_terminal_exterior (n : ℕ) (L : ℕ+)
    (ν : Fin (n+1)→ℕ+) (hν : StrictMono ν) :
    let s := fun j=>((ν j).val-1)*L.val
    let R := fun j=>(ν j).val*L.val
    let P := fun j=>if j=Fin.last n then (Finset.Icc (s j+1) (R j)).image (fun a=>(a,R j)) else
      ((Finset.Icc (s j+1) (R j))×ˢ(Finset.Icc (s j+1) (R j))).filter (fun v:ℕ×ℕ=>v.1≤v.2)
    ∀ x:(j:Fin (n+1))→↥(P j),
      let p := if n=0 then 0 else (x ⟨n-1,by omega⟩).val.2
      p≤s (Fin.last n) ∧ p<(x (Fin.last n)).val.1 ∧
        0<(x (Fin.last n)).val.1-p ∧ (x (Fin.last n)).val.2=R (Fin.last n) := by
  dsimp only
  intro x
  have h:=ordered_endpoint_terminal_exterior n L ν hν
    (fun j=>(x j).val.1) (fun j=>(x j).val.2) (endpoint_family_bounds n L ν x)
  exact ⟨h.1,h.2.1,h.2.2,endpoint_family_terminal_exit n L ν x⟩

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
