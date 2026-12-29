module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointPairs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Pi
import Lean.Elab.Tactic.Omega

/-! Exact endpoint sums for arbitrary signed summands, retaining zero spans
and a fixed terminal exit. These are finite changes of indexing only. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem sum_triangular_endpoint_pairs (s R : ℕ) (f : ℕ×ℕ→ℝ) :
    (∑v:↥(((Finset.Icc (s+1) R)×ˢ(Finset.Icc (s+1) R)).filter (fun v:ℕ×ℕ=>v.1≤v.2)),f v.val)=
      ∑a∈Finset.Icc (s+1) R,∑b∈Finset.Icc a R,f (a,b) := by
  rw [Finset.sum_coe_sort,Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a ha
  have hfilter : (Finset.Icc (s+1) R).filter (fun b=>a≤b)=Finset.Icc a R := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_Icc]
    have ha':=(Finset.mem_Icc.mp ha).1
    omega
  rw [← Finset.sum_filter,hfilter]

theorem sum_terminal_endpoint_pairs (s R : ℕ) (f : ℕ×ℕ→ℝ) :
    (∑v:↥((Finset.Icc (s+1) R).image (fun a=>(a,R))),f v.val)=
      ∑a∈Finset.Icc (s+1) R,f (a,R) := by
  rw [Finset.sum_coe_sort]
  apply Finset.sum_image
  intro a _ b _ h
  exact congrArg Prod.fst h

theorem sum_interior_endpoint_pairs (n : ℕ) (L : ℕ+) (ν : Fin (n+1)→ℕ+)
    (i : Fin n) (f : ℕ×ℕ→ℝ) :
    let s := fun j=>((ν j).val-1)*L.val
    let R := fun j=>(ν j).val*L.val
    let P := fun j=>if j=Fin.last n then (Finset.Icc (s j+1) (R j)).image (fun a=>(a,R j)) else
      ((Finset.Icc (s j+1) (R j))×ˢ(Finset.Icc (s j+1) (R j))).filter (fun v:ℕ×ℕ=>v.1≤v.2)
    (∑v:↥(P i.castSucc),f v.val)=
      ∑a∈Finset.Icc (s i.castSucc+1) (R i.castSucc),
        ∑b∈Finset.Icc a (R i.castSucc),f (a,b) := by
  dsimp only
  have hi : i.castSucc≠Fin.last n := by
    intro h
    have hval:=congrArg Fin.val h
    have hil:=i.isLt
    change i.val=n at hval
    omega
  rw [Finset.sum_coe_sort,ite_eq_right hi]
  simpa only [Finset.sum_coe_sort] using
    sum_triangular_endpoint_pairs (((ν i.castSucc).val-1)*L.val) ((ν i.castSucc).val*L.val) f

theorem sum_last_endpoint_pairs (n : ℕ) (L : ℕ+) (ν : Fin (n+1)→ℕ+)
    (f : ℕ×ℕ→ℝ) :
    let s := fun j=>((ν j).val-1)*L.val
    let R := fun j=>(ν j).val*L.val
    let P := fun j=>if j=Fin.last n then (Finset.Icc (s j+1) (R j)).image (fun a=>(a,R j)) else
      ((Finset.Icc (s j+1) (R j))×ˢ(Finset.Icc (s j+1) (R j))).filter (fun v:ℕ×ℕ=>v.1≤v.2)
    (∑v:↥(P (Fin.last n)),f v.val)=
      ∑a∈Finset.Icc (s (Fin.last n)+1) (R (Fin.last n)),f (a,R (Fin.last n)) := by
  dsimp only
  rw [Finset.sum_coe_sort,ite_eq_left rfl]
  simpa only [Finset.sum_coe_sort] using
    sum_terminal_endpoint_pairs (((ν (Fin.last n)).val-1)*L.val) ((ν (Fin.last n)).val*L.val) f

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
