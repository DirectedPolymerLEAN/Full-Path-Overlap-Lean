module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.CoordinateSums

/-! On a fixed-outside fiber, varying a typed pair is exactly a flat update
from any explicit reference pair. No endpoint independence is used. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem endpoint_split_flat_eq_update {ι : Type*} [DecidableEq ι]
    (P : ι→Finset (ℕ×ℕ)) (i : ι) (r v : ↥(P i))
    (y : (j:{j // j≠i})→↥(P j.val)) :
    let ref := (Equiv.piSplitAt i (fun j=>↥(P j))).symm (r,y)
    (fun j=>(((Equiv.piSplitAt i (fun j=>↥(P j))).symm (v,y)) j).val)=
      Function.update (fun j=>(ref j).val) i v.val := by
  intro ref
  funext j
  by_cases hji : j=i
  · subst j
    simp only [Function.update_self,Equiv.piSplitAt_symm_apply,dite_true]
  · simp only [ref,Function.update_of_ne hji,Equiv.piSplitAt_symm_apply,dite_eq_right hji]

theorem endpoint_update_short_bound_to_fibre {ι : Type*} [DecidableEq ι]
    (P : ι→Finset (ℕ×ℕ)) (W : (ι→ℕ×ℕ)→ℝ)
    (T : (i:ι)→↥(P i)→Prop) [∀i,DecidablePred (T i)] (ρ : ℝ)
    (hupdate : ∀x:(j:ι)→↥(P j),∀i:ι,
      (∑v:↥(P i),if T i v then W (Function.update (fun j=>(x j).val) i v.val) else 0)≤
        ρ*(∑v:↥(P i),W (Function.update (fun j=>(x j).val) i v.val)))
    (i : ι) (r : ↥(P i)) (y : (j:{j // j≠i})→↥(P j.val)) :
    (∑v:↥(P i),if T i v then
      W (fun j=>(((Equiv.piSplitAt i (fun j=>↥(P j))).symm (v,y)) j).val) else 0)≤
    ρ*(∑v:↥(P i),W (fun j=>(((Equiv.piSplitAt i (fun j=>↥(P j))).symm (v,y)) j).val)) := by
  let ref := (Equiv.piSplitAt i (fun j=>↥(P j))).symm (r,y)
  have h:=hupdate ref i
  have he (v:↥(P i)) :
      W (fun j=>(((Equiv.piSplitAt i (fun j=>↥(P j))).symm (v,y)) j).val)=
      W (Function.update (fun j=>(ref j).val) i v.val) :=
    congrArg W (endpoint_split_flat_eq_update P i r v y)
  calc
    _ = ∑v:↥(P i),if T i v then W (Function.update (fun j=>(ref j).val) i v.val) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases ht : T i v
      · simp only [ite_eq_left ht]
        exact he v
      · simp only [ite_eq_right ht]
    _ ≤ ρ*(∑v:↥(P i),W (Function.update (fun j=>(ref j).val) i v.val)) := h
    _ = _ := by
      apply congrArg (fun t:ℝ=>ρ*t)
      apply Finset.sum_congr rfl
      intro v _
      exact (he v).symm

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
