module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.PointwiseBlocks
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.CrossingRatio

/-! Actual uniform pointwise reduction, before any path averaging. The same
constant works for all block lengths, index carriers and spatial configurations. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
open LeanPractice.PathOverlap.Providers
public section

/-- The family must consist of ordered nonempty positive-time patterns, each
having at most L marks. No probabilistic independence is assumed or used. -/
theorem exists_actual_ordered_blocks_reduction :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (ι : Type) [LinearOrder ι]
      (L : ℕ+) (I : Finset ι) (A : ι → Finset ℕ) (hne : ∀ j, (A j).Nonempty),
      (∀ j ∈ I, (A j).card ≤ L.val) →
      (∀ j ∈ I, ∀ x ∈ A j, 0 < x) →
      (∀ i ∈ I, ∀ j ∈ I, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y) →
      ∀ y : ℕ → LatticeSite 3,
      let w : ℕ → ℕ → ℝ := fun i j =>
        simpleWalkTransitionProbability (by decide : 0 < 3) (j - i) (y j - y i) /
          (walkCollisionGreenFunction (by decide : 0 < 3)).toReal
      finiteChainWeight (fun i j => (1 + 1 / (L : ℝ)) * w i j) 0 (I.biUnion A) ≤
        C0 ^ I.card * ∏ j ∈ I,
          threeDimensionalRenewalGap
              ((A j).min' (hne j) - (((I.filter (fun i => i < j)).biUnion A).sup id)) *
            finiteChainWeight w ((A j).min' (hne j)) ((A j).erase ((A j).min' (hne j))) := by
  obtain ⟨Ctr, hCtr, hratio⟩ := exists_uniform_crossing_ratio_bound
  refine ⟨Ctr * Real.exp 1, mul_pos hCtr (Real.exp_pos 1), ?_⟩
  intro ι inst L I A hne hcard hpos horder y
  let w : ℕ → ℕ → ℝ := fun i j =>
    simpleWalkTransitionProbability (by decide : 0 < 3) (j - i) (y j - y i) /
      (walkCollisionGreenFunction (by decide : 0 < 3)).toReal
  have hG : 0 < (walkCollisionGreenFunction (by decide : 0 < 3)).toReal :=
    walkCollisionGreenFunction_toReal_pos (by decide) (by decide)
  have hw (i j : ℕ) : 0 ≤ w i j :=
    div_nonneg (simpleWalkTransitionProbability_nonneg (by decide) (j - i) (y j - y i)) hG.le
  have hc (i j : ℕ) (hij : i < j) : w i j ≤ Ctr * threeDimensionalRenewalGap (j - i) := by
    have hq : 0 < walkCollisionProbability (by decide : 0 < 3) (j - i) :=
      walkCollisionProbability_pos (by decide) (j - i)
    have hp := (div_le_iff₀ hq).mp (hratio (j - i) (Nat.sub_pos_of_lt hij) (y j - y i))
    calc
      _ ≤ (Ctr * walkCollisionProbability (by decide : 0 < 3) (j - i)) /
          (walkCollisionGreenFunction (by decide : 0 < 3)).toReal :=
        div_le_div_of_nonneg_right hp hG.le
      _ = _ := by unfold threeDimensionalRenewalGap; ring
  exact ordered_blocks_pointwise_reduction w hw threeDimensionalRenewalGap Ctr hc
    L I A hne hcard hpos horder

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
