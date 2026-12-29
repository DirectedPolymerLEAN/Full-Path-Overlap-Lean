module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingInterval
public import LeanPractice.PathOverlap.Internal.PathConcatenation

/-! Evaluation of the generic finite chains against the literal one-based
marked walk expansion. Relative suffix positions are proved from actual
walkPositionAt and finite concatenation, including suffix duration zero. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
open RenewalComparison
public section

theorem renewal_constrained_eq_chain_sum {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (z : ℝ) (s : WalkSteps d N) (w : ℕ → ℕ → ℝ)
    (hw : ∀ (a b : ℕ) (hab : a < b) (hbN : b ≤ N),
      w a b = (z / (walkCollisionGreenFunction hd).toReal) *
        simpleWalkTransitionProbability hd (b - a)
          (walkPositionAt hd s b hbN - walkPositionAt hd s a (hab.le.trans hbN))) :
    walkPinningRenewalConstrainedPartitionFunction hd hd3 z s =
      finiteConstrainedChainSum w N := by
  have hweight (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
      finiteChainWeight w 0 (A.map (Function.Embedding.subtype _)) =
        walkPinningMarkedWeight hd hd3 z s A := by
    rw [finiteChainWeight_map_marked_times]
    unfold walkPinningMarkedWeight
    apply Finset.prod_congr rfl
    intro k _
    exact hw _ _ (walkPinningPreviousMarkedTime_lt A k) (Finset.mem_Icc.mp k.property).2
  have hsup (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
      (A.map (Function.Embedding.subtype _)).sup id = A.sup (fun k => k.val) := by
    rw [Finset.sup_map]
    rfl
  unfold walkPinningRenewalConstrainedPartitionFunction
  calc
    _ = ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
        if (A.map (Function.Embedding.subtype _)).sup id = N then
          finiteChainWeight w 0 (A.map (Function.Embedding.subtype _)) else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      simp only [hsup, hweight]
    _ = _ := sum_subtype_finsets_eq_sum_powerset (Finset.Icc 1 N)
      (fun A => if A.sup id = N then finiteChainWeight w 0 A else 0)

theorem chain_sum_eq_prefix_actual {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (z : ℝ) (s : WalkSteps d N) (w : ℕ → ℕ → ℝ)
    (hw : ∀ (a b : ℕ) (hab : a < b) (hbN : b ≤ N),
      w a b = (z / (walkCollisionGreenFunction hd).toReal) *
        simpleWalkTransitionProbability hd (b - a)
          (walkPositionAt hd s b hbN - walkPositionAt hd s a (hab.le.trans hbN)))
    (M : ℕ) (hMN : M ≤ N) :
    finiteConstrainedChainSum w M =
      walkPinningRenewalConstrainedPartitionFunction hd hd3 z
        (fun j : Fin M => s (Fin.castLE hMN j)) := by
  symm
  apply renewal_constrained_eq_chain_sum hd hd3 z _ w
  intro a b hab hbM
  rw [walkPositionAt_prefix hd hMN s b hbM,
    walkPositionAt_prefix hd hMN s a (hab.le.trans hbM)]
  exact hw a b hab (hbM.trans hMN)

theorem walkPositionAt_segment {d M N : ℕ} (hd : 0 < d) (s : WalkSteps d N)
    (k : ℕ) (hkm : k + M ≤ N) (a : ℕ) (ha : a ≤ M) :
    walkPositionAt hd (fun j : Fin M => s ⟨k + j.val, by omega⟩) a ha =
      walkPositionAt hd s (k + a) (by omega) - walkPositionAt hd s k (by omega) := by
  let u : WalkSteps d (k + M) := fun j => s (Fin.castLE hkm j)
  let v : WalkSteps d k := fun j => s ⟨j.val, by omega⟩
  let t : WalkSteps d M := fun j => s ⟨k + j.val, by omega⟩
  have hu : u = Fin.append v t := by
    funext j
    refine Fin.addCases (fun l => ?_) (fun r => ?_) j
    · rw [Fin.append_left]
      rfl
    · rw [Fin.append_right]
      rfl
  have hright := walkPositionAt_append_right hd v t a ha
  have hleft := walkPositionAt_append_left hd v t k le_rfl
  rw [← hu] at hright hleft
  change walkPositionAt hd (fun j => s (Fin.castLE hkm j)) (k + a) _ =
    walkPositionAt hd v k le_rfl + walkPositionAt hd t a ha at hright
  rw [walkPositionAt_prefix hd hkm s (k + a) (by omega)] at hright
  change walkPositionAt hd (fun j => s (Fin.castLE hkm j)) k _ =
    walkPositionAt hd v k le_rfl at hleft
  rw [walkPositionAt_prefix hd hkm s k (by omega)] at hleft
  rw [← hleft] at hright
  apply (eq_sub_iff_add_eq).mpr
  rw [add_comm]
  exact hright.symm

theorem chain_sum_eq_segment_actual {d M N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (z : ℝ) (s : WalkSteps d N) (w : ℕ → ℕ → ℝ)
    (hw : ∀ (a b : ℕ) (hab : a < b) (hbN : b ≤ N),
      w a b = (z / (walkCollisionGreenFunction hd).toReal) *
        simpleWalkTransitionProbability hd (b - a)
          (walkPositionAt hd s b hbN - walkPositionAt hd s a (hab.le.trans hbN)))
    (k : ℕ) (hkm : k + M ≤ N) :
    finiteConstrainedChainSum (fun a b => w (k + a) (k + b)) M =
      walkPinningRenewalConstrainedPartitionFunction hd hd3 z
        (fun j : Fin M => s ⟨k + j.val, by omega⟩) := by
  symm
  apply renewal_constrained_eq_chain_sum hd hd3 z _ (fun a b => w (k + a) (k + b))
  intro a b hab hbM
  have hdisp :
      walkPositionAt hd (fun j : Fin M => s ⟨k + j.val, by omega⟩) b hbM -
        walkPositionAt hd (fun j : Fin M => s ⟨k + j.val, by omega⟩) a (hab.le.trans hbM) =
      walkPositionAt hd s (k + b) (by omega) - walkPositionAt hd s (k + a) (by omega) := by
    rw [walkPositionAt_segment hd s k hkm b hbM,
      walkPositionAt_segment hd s k hkm a (hab.le.trans hbM)]
    abel
  rw [hdisp]
  simpa only [Nat.add_sub_add_left] using
    hw (k + a) (k + b) (Nat.add_lt_add_left hab k) (by omega)


theorem renewal_constrained_straddling {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (z : ℝ) (s : WalkSteps d N) (w : ℕ → ℕ → ℝ)
    (hw : ∀ (a b : ℕ) (hab : a < b) (hbN : b ≤ N),
      w a b = (z / (walkCollisionGreenFunction hd).toReal) *
        simpleWalkTransitionProbability hd (b - a)
          (walkPositionAt hd s b hbN - walkPositionAt hd s a (hab.le.trans hbN)))
    (L : ℕ+) (hLN : L.val ≤ N) :
    walkPinningRenewalConstrainedPartitionFunction hd hd3 z s =
      ∑ i : Fin L.val,
        walkPinningRenewalConstrainedPartitionFunction hd hd3 z
          (fun k : Fin i.val => s ⟨k.val, by have hi := i.isLt; omega⟩) *
        ∑ j : Fin (N - L.val + 1), w i.val (N - j.val) *
          walkPinningRenewalConstrainedPartitionFunction hd hd3 z
            (fun k : Fin j.val => s ⟨(N - j.val) + k.val, by
              have hj := j.isLt
              omega⟩) := by
  rw [renewal_constrained_eq_chain_sum hd hd3 z s w hw,
    finiteConstrainedChainSum_straddling_fin w L N hLN]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg₂ (fun x y : ℝ => x * y)
  · exact chain_sum_eq_prefix_actual hd hd3 z s w hw i.val
      (i.isLt.le.trans hLN)
  · apply Finset.sum_congr rfl
    intro j _
    apply congrArg (fun x : ℝ => w i.val (N - j.val) * x)
    apply chain_sum_eq_segment_actual hd hd3 z s w hw (N - j.val)
    have hj := j.isLt
    omega

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
