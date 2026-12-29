module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-! A finite labelled pattern is uniquely its family of nonempty fibres.
The two maps are literal union and intersection, without choice or defaults. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

variable {α β : Type*} [DecidableEq β]

theorem fibre_blocks_disjoint (S : Finset α) (I : Finset β) (label : α → β)
    (B : I → Finset α) (hB : ∀j:I,B j=S.filter (fun x=>label x=j.val))
    (i j : I) (hij : i≠j) : Disjoint (B i) (B j) := by
  apply Finset.disjoint_left.mpr
  intro x hi hj
  rw [hB i] at hi
  rw [hB j] at hj
  exact hij (Subtype.ext ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))

variable [DecidableEq α]

theorem fibre_family_union_properties (S : Finset α) (I : Finset β) (label : α → β)
    (B : I → Finset α) (hB : ∀j:I,B j=S.filter (fun x=>label x=j.val))
    (v : (j:I) → ↥((B j).powerset.filter Finset.Nonempty)) :
    (Finset.univ.biUnion (fun j:I=>(v j).val))⊆S ∧
    (Finset.univ.biUnion (fun j:I=>(v j).val)).image label=I ∧
    ∀j:I,(Finset.univ.biUnion (fun j:I=>(v j).val))∩B j=(v j).val := by
  have hsub (j:I) : (v j).val⊆B j :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp (v j).property).1
  have hmem (j:I) (x:α) (hx:x∈(v j).val) : x∈S ∧ label x=j.val := by
    have h:=hsub j hx
    rw [hB j] at h
    exact Finset.mem_filter.mp h
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,_,hx⟩:=Finset.mem_biUnion.mp hx
    exact (hmem j x hx).1
  · ext y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
      obtain ⟨j,_,hx⟩:=Finset.mem_biUnion.mp hx
      rw [(hmem j x hx).2]
      exact j.property
    · intro hy
      let j:I:=⟨y,hy⟩
      obtain ⟨x,hx⟩:=(Finset.mem_filter.mp (v j).property).2
      exact Finset.mem_image.mpr ⟨x,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩,(hmem j x hx).2⟩
  · intro j
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hx,hxj⟩
      obtain ⟨i,_,hxi⟩:=Finset.mem_biUnion.mp hx
      rw [hB j] at hxj
      have hij : i=j := Subtype.ext ((hmem i x hxi).2.symm.trans (Finset.mem_filter.mp hxj).2)
      subst i
      exact hxi
    · intro hx
      exact ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩,hsub j hx⟩

theorem pattern_intersection_fibres (S A : Finset α) (I : Finset β) (label : α → β)
    (B : I → Finset α) (hB : ∀j:I,B j=S.filter (fun x=>label x=j.val))
    (hAS : A⊆S) (hAI : A.image label=I) :
    (∀j:I,(A∩B j).Nonempty) ∧
      Finset.univ.biUnion (fun j:I=>A∩B j)=A := by
  constructor
  · intro j
    have hj : j.val∈A.image label := hAI.symm ▸ j.property
    obtain ⟨x,hx,hlabel⟩:=Finset.mem_image.mp hj
    refine ⟨x,Finset.mem_inter.mpr ⟨hx,?_⟩⟩
    rw [hB j]
    exact Finset.mem_filter.mpr ⟨hAS hx,hlabel⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨j,_,hx⟩:=Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hx).1
    · intro hx
      have hj : label x∈I := hAI ▸ Finset.mem_image.mpr ⟨x,hx,rfl⟩
      let j:I:=⟨label x,hj⟩
      refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hx,?_⟩⟩
      rw [hB j]
      exact Finset.mem_filter.mpr ⟨hAS hx,rfl⟩

/-- Equality for arbitrary signed summands; fibre nonemptiness is derived from
exact equality of the visited-label image, not assumed for a decomposition. -/
theorem sum_patterns_by_nonempty_fibres (S : Finset α) (I : Finset β) (label : α → β)
    (B : I → Finset α) (hB : ∀j:I,B j=S.filter (fun x=>label x=j.val))
    (f : Finset α → ℝ) :
    (∑A∈S.powerset,if A.image label=I then f A else 0)=
      ∑v:((j:I) → ↥((B j).powerset.filter Finset.Nonempty)),
        f (Finset.univ.biUnion (fun j:I=>(v j).val)) := by
  let G := ↥(S.powerset.filter (fun A=>A.image label=I))
  let V := (j:I) → ↥((B j).powerset.filter Finset.Nonempty)
  let toFamily : G → V := fun A j => ⟨A.val∩B j,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      (pattern_intersection_fibres S A.val I label B hB
        (Finset.mem_powerset.mp (Finset.mem_filter.mp A.property).1)
        (Finset.mem_filter.mp A.property).2).1 j⟩⟩
  have hinv (A:G) : Finset.univ.biUnion (fun j:I=>(toFamily A j).val)=A.val :=
    (pattern_intersection_fibres S A.val I label B hB
      (Finset.mem_powerset.mp (Finset.mem_filter.mp A.property).1)
      (Finset.mem_filter.mp A.property).2).2
  calc
    _ = ∑A:G,f A.val := by rw [Finset.sum_coe_sort,Finset.sum_filter]
    _ = _ := by
      apply Finset.sum_bij (fun A _ => toFamily A)
      · intro A _
        exact Finset.mem_univ _
      · intro A _ A' _ h
        apply Subtype.ext
        calc
          A.val = Finset.univ.biUnion (fun j:I=>(toFamily A j).val) := (hinv A).symm
          _ = Finset.univ.biUnion (fun j:I=>(toFamily A' j).val) :=
            congrArg (fun v:V=>Finset.univ.biUnion (fun j:I=>(v j).val)) h
          _ = A'.val := hinv A'
      · intro v _
        have hv:=fibre_family_union_properties S I label B hB v
        let A:G:=⟨Finset.univ.biUnion (fun j:I=>(v j).val),
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hv.1,hv.2.1⟩⟩
        refine ⟨A,Finset.mem_univ _,?_⟩
        funext j
        apply Subtype.ext
        exact hv.2.2 j
      · intro A _
        exact congrArg f (hinv A).symm

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
