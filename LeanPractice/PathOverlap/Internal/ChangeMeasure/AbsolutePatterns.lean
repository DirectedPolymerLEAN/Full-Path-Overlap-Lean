module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingChains
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalBlockProbability

/-! Representation adapters from the literal marked-time products to absolute
finite patterns. No estimate or probability law is assumed or redefined. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open RenewalComparison ConstrainedSummability
public section

theorem visited_blocks_map_eq_absolute_image {N : ℕ} (L : ℕ+)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    (walkPinningVisitedBlocks L A).map (Function.Embedding.subtype _) =
      (A.map (Function.Embedding.subtype _)).image (fun k=>(k-1)/L.val+1) := by
  calc
    _ = (walkPinningVisitedBlocks L A).image (fun j:ℕ+=>j.val) := Finset.map_eq_image _ _
    _ = A.image (fun k=>(k.val-1)/L.val+1) := Finset.image_image
    _ = _ := by
      rw [Finset.map_eq_image,Finset.image_image]
      rfl

theorem visited_blocks_eq_iff_absolute_image {N : ℕ} (L : ℕ+)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (I : Finset ℕ+) :
    walkPinningVisitedBlocks L A=I ↔
      (A.map (Function.Embedding.subtype _)).image (fun k=>(k-1)/L.val+1)=
        I.map (Function.Embedding.subtype _) := by
  constructor
  · intro h
    exact (visited_blocks_map_eq_absolute_image L A).symm.trans
      (congrArg (fun S:Finset ℕ+=>S.map (Function.Embedding.subtype _)) h)
  · intro h
    exact (Finset.map_injective (α:=ℕ+) (Function.Embedding.subtype _))
      ((visited_blocks_map_eq_absolute_image L A).trans h)

theorem sum_marked_block_products_eq_absolute (N : ℕ) (hN : 0<N)
    (L : ℕ+) (I : Finset ℕ+) (w : ℕ → ℕ → ℝ) :
    (∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
      if A.sup (fun k=>k.val)=N ∧ walkPinningVisitedBlocks L A=I then
        ∏ k∈A,w (walkPinningPreviousMarkedTime A k).val k.val else 0)=
    ∑ A∈(Finset.Icc 1 N).powerset,
      if A.image (fun k=>(k-1)/L.val+1)=I.map (Function.Embedding.subtype _) then
        (if N∈A then finiteChainWeight w 0 A else 0) else 0 := by
  calc
    _ = ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
        if (A.map (Function.Embedding.subtype _)).image (fun k=>(k-1)/L.val+1)=
            I.map (Function.Embedding.subtype _) then
          (if N∈A.map (Function.Embedding.subtype _) then
            finiteChainWeight w 0 (A.map (Function.Embedding.subtype _)) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      have hsub : A.map (Function.Embedding.subtype _)⊆Finset.Icc 1 N := by
        intro k hk
        obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp hk
        exact j.property
      have hsup : (A.map (Function.Embedding.subtype _)).sup id=A.sup (fun k=>k.val) := by
        rw [Finset.sup_map]
        rfl
      have hterminal : A.sup (fun k=>k.val)=N ↔ N∈A.map (Function.Embedding.subtype _) := by
        rw [← hsup]
        exact sup_eq_terminal_iff_mem hN hsub
      rw [← finiteChainWeight_map_marked_times w N A]
      simp only [hterminal,visited_blocks_eq_iff_absolute_image]
      by_cases hV :
          (A.map (Function.Embedding.subtype _)).image (fun k=>(k-1)/L.val+1)=
            I.map (Function.Embedding.subtype _)
      · simp only [hV,and_true,ite_true]
      · simp only [hV,and_false,ite_false]
    _ = _ := sum_subtype_finsets_eq_sum_powerset (Finset.Icc 1 N)
      (fun A=>if A.image (fun k=>(k-1)/L.val+1)=I.map (Function.Embedding.subtype _) then
        (if N∈A then finiteChainWeight w 0 A else 0) else 0)

/-- The only premise is a literal representation of the increasing-time marked
transition weights. It asserts no estimate or unfinished mathematical step. -/
theorem coarse_partition_eq_absolute_patterns {d N : ℕ} (hd : 0<d) (hd3 : 3≤d)
    (hN : 0<N) (z : ℝ) (L : ℕ+) (s : WalkSteps d N) (I : Finset ℕ+)
    (w : ℕ → ℕ → ℝ)
    (hW : ∀ (a b : ℕ) (hab : a<b) (hbN : b≤N),
      w a b=(z/(walkCollisionGreenFunction hd).toReal)*
        simpleWalkTransitionProbability hd (b-a)
          (walkPositionAt hd s b hbN-walkPositionAt hd s a (hab.le.trans hbN))) :
    walkPinningCoarsePartitionFunction hd hd3 z L s I=
      ∑ A∈(Finset.Icc 1 N).powerset,
        if A.image (fun k=>(k-1)/L.val+1)=I.map (Function.Embedding.subtype _) then
          (if N∈A then finiteChainWeight w 0 A else 0) else 0 := by
  rw [← sum_marked_block_products_eq_absolute N hN L I w]
  unfold walkPinningCoarsePartitionFunction
  apply Finset.sum_congr rfl
  intro A _
  split_ifs
  · unfold walkPinningMarkedWeight
    apply Finset.prod_congr rfl
    intro k _
    exact (hW _ _ (walkPinningPreviousMarkedTime_lt A k) (Finset.mem_Icc.mp k.property).2).symm
  · rfl

/-- Closed conversion of the frozen renewal probability, with its exact q/G
normalization and no representation hypothesis. -/
theorem renewal_block_probability_eq_absolute_patterns {d : ℕ} (hd : 0<d) (hd3 : 3≤d)
    (N : ℕ) (hN : 0<N) (L : ℕ+) (I : Finset ℕ+) :
    walkPinningRenewalBlockProbability hd hd3 N L I=
      ∑ A∈(Finset.Icc 1 N).powerset,
        if A.image (fun k=>(k-1)/L.val+1)=I.map (Function.Embedding.subtype _) then
          (if N∈A then finiteChainWeight
            (fun a b=>walkCollisionProbability hd (b-a)/(walkCollisionGreenFunction hd).toReal)
            0 A else 0) else 0 := by
  exact sum_marked_block_products_eq_absolute N hN L I
    (fun a b=>walkCollisionProbability hd (b-a)/(walkCollisionGreenFunction hd).toReal)

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
