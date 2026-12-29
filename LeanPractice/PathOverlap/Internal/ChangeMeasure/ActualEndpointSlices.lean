module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.ActualComparison
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointPairSums
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointExteriors

/-! A single actual comparison choice for every typed endpoint slice. All
exterior and carrier premises are proved, including the terminal slice. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Providers
public section

theorem actual_renewal_gap_nonneg_all (n : ℕ) : 0≤threeDimensionalRenewalGap n := by
  unfold threeDimensionalRenewalGap
  exact (div_pos (walkCollisionProbability_pos (by decide) n)
    (walkCollisionGreenFunction_toReal_pos (by decide) (by decide))).le

theorem actual_endpoint_short_slices (ρ : ℝ) (hρ : 0<ρ) :
    let K : ℕ→ℝ := threeDimensionalRenewalGap
    let u : ℕ→ℝ := fun t=>DirectedPolymer.renewalMassFunction (fun _ g=>K g.val) 0 t (Nat.zero_le _)
    ∃ ε : ℝ,0<ε ∧ ε≤1/4 ∧ ∃ L0 : ℕ+,4≤L0.val ∧
      ∀L:ℕ+,L0≤L→∀n:ℕ,∀ν:Fin (n+1)→ℕ+,StrictMono ν→
        let s := fun j=>((ν j).val-1)*L.val
        let R := fun j=>(ν j).val*L.val
        let P := fun j=>if j=Fin.last n then (Finset.Icc (s j+1) (R j)).image (fun a=>(a,R j)) else
          ((Finset.Icc (s j+1) (R j))×ˢ(Finset.Icc (s j+1) (R j))).filter (fun v:ℕ×ℕ=>v.1≤v.2)
        ∀x:(j:Fin (n+1))→↥(P j),
        (∀i:Fin n,
          let p := if i.val=0 then 0 else (x ⟨i.val-1,by have hi:=i.isLt; omega⟩).val.2
          let q := (x i.succ).val.1
          (∑v:↥(P i.castSucc),if ((v.val.2-v.val.1:ℕ):ℝ)≤ε*(L.val:ℝ) then
            K (v.val.1-p)*u (v.val.2-v.val.1)*K (q-v.val.2) else 0)≤
          ρ*(∑v:↥(P i.castSucc),K (v.val.1-p)*u (v.val.2-v.val.1)*K (q-v.val.2))) ∧
        (let p := if n=0 then 0 else (x ⟨n-1,by omega⟩).val.2;
          (∑v:↥(P (Fin.last n)),if ((v.val.2-v.val.1:ℕ):ℝ)≤ε*(L.val:ℝ) then
            K (v.val.1-p)*u (v.val.2-v.val.1) else 0)≤
          ρ*(∑v:↥(P (Fin.last n)),K (v.val.1-p)*u (v.val.2-v.val.1))) := by
  intro K u
  obtain ⟨ε,hε,hε1,L0,hL0,h⟩:=actual_uniform_short_span_comparison ρ hρ
  refine ⟨ε,hε,hε1,L0,hL0,?_⟩
  intro L hL n ν hν
  dsimp only
  intro x
  constructor
  · intro i
    have hg:=endpoint_family_interior_exteriors n L ν hν x i
    have hl:=(h L hL).1 (((ν i.castSucc).val-1)*L.val)
      (if i.val=0 then 0 else (x ⟨i.val-1,by have hi:=i.isLt; omega⟩).val.2)
      (x i.succ).val.1 hg.1 hg.2.1
    have he:=positive_block_start_add_length (ν i.castSucc) L
    let p := if i.val=0 then 0 else (x ⟨i.val-1,by have hi:=i.isLt; omega⟩).val.2
    let q := (x i.succ).val.1
    rw [sum_interior_endpoint_pairs n L ν i (fun v=>
      if ((v.2-v.1:ℕ):ℝ)≤ε*(L.val:ℝ) then K (v.1-p)*u (v.2-v.1)*K (q-v.2) else 0),
      sum_interior_endpoint_pairs n L ν i (fun v=>K (v.1-p)*u (v.2-v.1)*K (q-v.2))]
    simpa only [he] using hl
  · have hg:=endpoint_family_terminal_exterior n L ν hν x
    have hl:=(h L hL).2 (((ν (Fin.last n)).val-1)*L.val)
      (if n=0 then 0 else (x ⟨n-1,by omega⟩).val.2) hg.1
    have he:=positive_block_start_add_length (ν (Fin.last n)) L
    let p := if n=0 then 0 else (x ⟨n-1,by omega⟩).val.2
    rw [sum_last_endpoint_pairs n L ν (fun v=>
      if ((v.2-v.1:ℕ):ℝ)≤ε*(L.val:ℝ) then K (v.1-p)*u (v.2-v.1) else 0),
      sum_last_endpoint_pairs n L ν (fun v=>K (v.1-p)*u (v.2-v.1))]
    simpa only [he] using hl

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
