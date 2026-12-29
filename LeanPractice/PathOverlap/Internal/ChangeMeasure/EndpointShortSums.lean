module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointProductSums

/-! Restrict the exact coordinate product sums by a predicate. The adjacent
kernels stay inside the sum; only unchanged factors are moved outside. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem sum_short_endpoint_product_update_last {n : ℕ} (K u : ℕ→ℝ)
    (x : Fin (n+1)→ℕ×ℕ) (C : Finset (ℕ×ℕ)) (T : ℕ×ℕ→Prop) [DecidablePred T] :
    let f := fun (y:Fin (n+1)→ℕ×ℕ) (j:Fin (n+1))=>
      K ((y j).1-(if j.val=0 then 0 else (y ⟨j.val-1,by omega⟩).2))*u ((y j).2-(y j).1)
    let W := fun (y:Fin (n+1)→ℕ×ℕ)=>∏j,f y j
    let p := if n=0 then 0 else (x ⟨n-1,by omega⟩).2
    (∑v∈C,if T v then W (Function.update x (Fin.last n) v) else 0)=
      (∏j∈Finset.univ.erase (Fin.last n),f x j)*
        ∑v∈C,if T v then K (v.1-p)*u (v.2-v.1) else 0 := by
  intro f W p
  calc
    _ = ∑v∈C.filter T,W (Function.update x (Fin.last n) v) := by rw [Finset.sum_filter]
    _ = (∏j∈Finset.univ.erase (Fin.last n),f x j)*
        ∑v∈C.filter T,K (v.1-p)*u (v.2-v.1) :=
      sum_endpoint_product_update_last K u x (C.filter T)
    _ = _ := by rw [Finset.sum_filter]

theorem sum_short_endpoint_product_update_interior {n : ℕ} (K u : ℕ→ℝ)
    (x : Fin (n+1)→ℕ×ℕ) (i : Fin n) (C : Finset (ℕ×ℕ))
    (T : ℕ×ℕ→Prop) [DecidablePred T] :
    let f := fun (y:Fin (n+1)→ℕ×ℕ) (j:Fin (n+1))=>
      K ((y j).1-(if j.val=0 then 0 else (y ⟨j.val-1,by omega⟩).2))*u ((y j).2-(y j).1)
    let W := fun (y:Fin (n+1)→ℕ×ℕ)=>∏j,f y j
    let p := if i.val=0 then 0 else (x ⟨i.val-1,by omega⟩).2
    let q := (x i.succ).1
    (∑v∈C,if T v then W (Function.update x i.castSucc v) else 0)=
      (u ((x i.succ).2-(x i.succ).1)*
        ∏j∈(Finset.univ.erase i.castSucc).erase i.succ,f x j)*
          ∑v∈C,if T v then K (v.1-p)*u (v.2-v.1)*K (q-v.2) else 0 := by
  intro f W p q
  calc
    _ = ∑v∈C.filter T,W (Function.update x i.castSucc v) := by rw [Finset.sum_filter]
    _ = (u ((x i.succ).2-(x i.succ).1)*
        ∏j∈(Finset.univ.erase i.castSucc).erase i.succ,f x j)*
          ∑v∈C.filter T,K (v.1-p)*u (v.2-v.1)*K (q-v.2) :=
      sum_endpoint_product_update_interior K u x i (C.filter T)
    _ = _ := by rw [Finset.sum_filter]

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
