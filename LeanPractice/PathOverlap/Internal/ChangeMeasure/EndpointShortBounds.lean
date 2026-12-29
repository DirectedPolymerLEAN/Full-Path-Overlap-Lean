module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointShortSums
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.ActualEndpointSlices

/-! Closed actual short-span coordinate bounds. One joint comparison choice
precedes every number of blocks, label family, endpoint family and coordinate. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Providers
public section

theorem actual_endpoint_update_short_bound (ρ : ℝ) (hρ : 0<ρ) :
    let K : ℕ→ℝ := threeDimensionalRenewalGap
    let u : ℕ→ℝ := fun t=>DirectedPolymer.renewalMassFunction (fun _ g=>K g.val) 0 t (Nat.zero_le _)
    ∃ ε : ℝ,0<ε ∧ ε≤1/4 ∧ ∃ L0 : ℕ+,4≤L0.val ∧
      ∀L:ℕ+,L0≤L→∀n:ℕ,∀ν:Fin (n+1)→ℕ+,StrictMono ν→
        let s := fun j=>((ν j).val-1)*L.val
        let R := fun j=>(ν j).val*L.val
        let P := fun j=>if j=Fin.last n then (Finset.Icc (s j+1) (R j)).image (fun a=>(a,R j)) else
          ((Finset.Icc (s j+1) (R j))×ˢ(Finset.Icc (s j+1) (R j))).filter (fun v:ℕ×ℕ=>v.1≤v.2)
        let W := fun (y:Fin (n+1)→ℕ×ℕ)=>∏j,
          K ((y j).1-(if j.val=0 then 0 else (y ⟨j.val-1,by omega⟩).2))*u ((y j).2-(y j).1)
        ∀x:(j:Fin (n+1))→↥(P j),∀i:Fin (n+1),
          (∑v:↥(P i),if ((v.val.2-v.val.1:ℕ):ℝ)≤ε*(L.val:ℝ) then
            W (Function.update (fun j=>(x j).val) i v.val) else 0)≤
          ρ*(∑v:↥(P i),W (Function.update (fun j=>(x j).val) i v.val)) := by
  intro K u
  obtain ⟨ε,hε,hε1,L0,hL0,h⟩:=actual_endpoint_short_slices ρ hρ
  refine ⟨ε,hε,hε1,L0,hL0,?_⟩
  intro L hL n ν hν s R P W x i
  let xflat := fun j=>(x j).val
  let f := fun (y:Fin (n+1)→ℕ×ℕ) (j:Fin (n+1))=>
    K ((y j).1-(if j.val=0 then 0 else (y ⟨j.val-1,by omega⟩).2))*u ((y j).2-(y j).1)
  let T := fun v:ℕ×ℕ=>((v.2-v.1:ℕ):ℝ)≤ε*(L.val:ℝ)
  have hfnonneg (j : Fin (n+1)) : 0≤f xflat j :=
    mul_nonneg (actual_renewal_gap_nonneg_all _ ) (actual_renewal_mass_nonneg _)
  have hrows:=h L hL n ν hν x
  refine Fin.lastCases ?_ (fun j=>?_) i
  · let C := ∏j∈Finset.univ.erase (Fin.last n),f xflat j
    let p := if n=0 then 0 else (xflat ⟨n-1,by omega⟩).2
    let F := fun v:ℕ×ℕ=>K (v.1-p)*u (v.2-v.1)
    have hC : 0≤C := Finset.prod_nonneg (fun j _=>hfnonneg j)
    have hs :
        (∑v:↥(P (Fin.last n)),if T v.val then W (Function.update xflat (Fin.last n) v.val) else 0)=
        C*(∑v:↥(P (Fin.last n)),if T v.val then F v.val else 0) := by
      calc
        _ = ∑v∈P (Fin.last n),if T v then W (Function.update xflat (Fin.last n) v) else 0 := Finset.sum_coe_sort _ _
        _ = C*(∑v∈P (Fin.last n),if T v then F v else 0) :=
          sum_short_endpoint_product_update_last K u xflat (P (Fin.last n)) T
        _ = _ := congrArg (fun t:ℝ=>C*t) (Finset.sum_coe_sort (P (Fin.last n)) (fun v=>if T v then F v else 0)).symm
    have hf : (∑v:↥(P (Fin.last n)),W (Function.update xflat (Fin.last n) v.val))=
        C*(∑v:↥(P (Fin.last n)),F v.val) := by
      calc
        _ = ∑v∈P (Fin.last n),W (Function.update xflat (Fin.last n) v) := Finset.sum_coe_sort _ _
        _ = C*(∑v∈P (Fin.last n),F v) := sum_endpoint_product_update_last K u xflat (P (Fin.last n))
        _ = _ := congrArg (fun t:ℝ=>C*t) (Finset.sum_coe_sort (P (Fin.last n)) F).symm
    rw [hs,hf]
    calc
      _ ≤ C*(ρ*(∑v:↥(P (Fin.last n)),F v.val)) :=
        mul_le_mul_of_nonneg_left hrows.2 hC
      _ = _ := mul_left_comm _ _ _
  · let C := u ((xflat j.succ).2-(xflat j.succ).1)*
      ∏k∈(Finset.univ.erase j.castSucc).erase j.succ,f xflat k
    let p := if j.val=0 then 0 else (xflat ⟨j.val-1,by omega⟩).2
    let q := (xflat j.succ).1
    let F := fun v:ℕ×ℕ=>K (v.1-p)*u (v.2-v.1)*K (q-v.2)
    have hC : 0≤C := mul_nonneg (actual_renewal_mass_nonneg _)
      (Finset.prod_nonneg (fun k _=>hfnonneg k))
    have hs :
        (∑v:↥(P j.castSucc),if T v.val then W (Function.update xflat j.castSucc v.val) else 0)=
        C*(∑v:↥(P j.castSucc),if T v.val then F v.val else 0) := by
      calc
        _ = ∑v∈P j.castSucc,if T v then W (Function.update xflat j.castSucc v) else 0 := Finset.sum_coe_sort _ _
        _ = C*(∑v∈P j.castSucc,if T v then F v else 0) :=
          sum_short_endpoint_product_update_interior K u xflat j (P j.castSucc) T
        _ = _ := congrArg (fun t:ℝ=>C*t) (Finset.sum_coe_sort (P j.castSucc) (fun v=>if T v then F v else 0)).symm
    have hf : (∑v:↥(P j.castSucc),W (Function.update xflat j.castSucc v.val))=
        C*(∑v:↥(P j.castSucc),F v.val) := by
      calc
        _ = ∑v∈P j.castSucc,W (Function.update xflat j.castSucc v) := Finset.sum_coe_sort _ _
        _ = C*(∑v∈P j.castSucc,F v) := sum_endpoint_product_update_interior K u xflat j (P j.castSucc)
        _ = _ := congrArg (fun t:ℝ=>C*t) (Finset.sum_coe_sort (P j.castSucc) F).symm
    rw [hs,hf]
    calc
      _ ≤ C*(ρ*(∑v:↥(P j.castSucc),F v.val)) :=
        mul_le_mul_of_nonneg_left (hrows.1 j) hC
      _ = _ := mul_left_comm _ _ _

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
