module

public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt

import LeanPractice.PathOverlap.LibraryComparison.SimpleSymmetricPartitionFunctions
import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMaximal

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal

open MeasureTheory ProbabilityTheory LibraryComparison
open scoped ENNReal

private theorem signed_walk_event_le {d : ℕ+} {n : ℕ}
    (A : WalkSteps (d : ℕ) n → Prop) (E : Set (DirectedPolymer.PathIncrements d n))
    (h : ∀ s, A s → encodedWalk (d := d) s ∈ E) :
    (∑ s : WalkSteps (d : ℕ) n, if A s then (1 : ℝ) else 0) / (2 * (d.val : ℝ)) ^ n ≤
      (Measure.pi (fun _ : Fin n => (DirectedPolymer.simpleSymmetricStepDistribution d).toMeasure)).real E := by
  let μ := Measure.pi (fun _ : Fin n => (DirectedPolymer.simpleSymmetricStepDistribution d).toMeasure)
  let T := Finset.univ.filter A
  let F := fun s : WalkSteps (d : ℕ) n => ({encodedWalk (d := d) s} : Set _)
  have hd : (↑T : Set _).PairwiseDisjoint F := by
    intro s _ t _ hst
    exact Set.disjoint_singleton.mpr (fun eq => hst (encodedWalk_injective eq))
  have hsub : (⋃ s ∈ T, F s) ⊆ E := by
    refine Set.iUnion_subset fun s => Set.iUnion_subset fun hs => ?_
    exact Set.singleton_subset_iff.mpr (h s (Finset.mem_filter.mp hs).2)
  refine le_trans ?_ (measureReal_mono (μ := μ) hsub)
  rw [measureReal_biUnion_finset hd (fun s _ => measurableSet_singleton _),
    ← Finset.sum_filter A (fun _ => (1 : ℝ)), Finset.sum_div]
  apply le_of_eq
  refine Finset.sum_congr rfl fun s _ => ?_
  have hp : μ (F s) = DirectedPolymer.referencePathProbability
      (DirectedPolymer.simpleSymmetricStepDistribution d) (encodedWalk s) := by
    unfold μ F
    rw [Measure.pi_singleton]
    exact Finset.prod_congr rfl fun _ _ =>
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
  rw [measureReal_def, hp, encoded_referenceProbability, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat, inv_pow, one_div]

public section

theorem walk_maximal_displacement_le : (
∀ (d : ℕ) (hd : 0 < d) (n : ℕ+) (R : ℝ) (_hR : 0 < R),
  (∑ s : WalkSteps d n.val,
    if ∃ (i : ℕ) (hi : i ≤ n.val) (j : Fin d),
      R ≤ |(walkPositionAt hd s i hi j : ℝ)|
    then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ n.val ≤
      (n.val : ℝ) / R ^ 2
) := by
  intro d hd n R hR
  let D : ℕ+ := ⟨d, hd⟩
  have hn : (0 : ℝ) < n.val := Nat.cast_pos.mpr n.property
  have hs := Real.sqrt_pos.2 hn
  have bound := DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le
    D 0 n.val 0 ⟨0, le_rfl, Nat.zero_le _⟩ ⟨n.val, Nat.zero_le _, le_rfl⟩
    n.property (R / Real.sqrt (n.val : ℝ)) (div_pos hR hs)
  have heq : 1 / (R / Real.sqrt (n.val : ℝ)) ^ 2 = (n.val : ℝ) / R ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn.le, one_div, inv_div]
  let A := fun s : WalkSteps d n.val =>
    ∃ (i : ℕ) (hi : i ≤ n.val) (j : Fin d), R ≤ |(walkPositionAt hd s i hi j : ℝ)|
  refine le_trans ?_ ((signed_walk_event_le (d := D) (n := n.val) A _ ?_).trans
    (bound.trans_eq heq))
  · apply le_of_eq
    refine congrArg (fun y : ℝ => y / (2 * (d : ℝ)) ^ n.val) (Finset.sum_congr rfl ?_)
    intro s _
    by_cases h : A s <;> simp only [A] at h ⊢ <;> simp only [h, ↓reduceIte]
  intro s h
  obtain ⟨i, hi, j, hj⟩ := h
  refine ⟨⟨i, Nat.zero_le _, hi⟩, Nat.zero_le _, hi, ?_⟩
  have hzero : walkPositionAt hd s 0 (Nat.zero_le n.val) = 0 := by
    funext k
    simp [walkPositionAt]
  change R / Real.sqrt (n.val : ℝ) * Real.sqrt (n.val : ℝ) ≤
    ‖DirectedPolymer.pathPosition 0 n.val 0 (encodedWalk (d := D) s)
        ⟨i, Nat.zero_le _, hi⟩ -
      DirectedPolymer.pathPosition 0 n.val 0 (encodedWalk (d := D) s)
        ⟨0, le_rfl, Nat.zero_le _⟩‖
  rw [div_mul_cancel₀ R hs.ne', encoded_position (d := D) s i hi,
    encoded_position (d := D) s 0 (Nat.zero_le _), hzero]
  change R ≤ ‖walkPositionAt hd s i hi - (0 : LatticeSite d)‖
  rw [sub_zero]
  refine le_trans ?_ (norm_le_pi_norm (walkPositionAt hd s i hi) j)
  rwa [Int.norm_eq_abs]

end
end LeanPractice.PathOverlap.Internal
