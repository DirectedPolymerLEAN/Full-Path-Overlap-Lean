module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.LocalAllSpans
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.LocalPatternAverage

/-! Closed actual-model bound for the full-block average of the local
constrained marked sum. The cutoff precedes every pair of physical endpoints. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.ConditionalMean
public section

theorem local_pattern_sum_eventually_small
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ L0 : ℕ+, ∀ L : ℕ+, L0 ≤ L →
      ∃ K : ℝ, 0 < K ∧ ∀ a b : Fin (L.val + 1), ∀ _hab : a ≤ b,
        1 ≤ a.val →
        (∑ s : WalkSteps 3 L.val,
          walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s {1}
            (by intro k hk; have hk1 := Finset.mem_singleton.mp hk; subst k; simp) *
          ∑ A : {A : Finset ↥(Finset.Icc (1 : ℕ) L.val) //
            (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
              max a.val (A.sup (fun k => k.val)) = b.val},
            ∏ k ∈ A.val,
              simpleWalkTransitionProbability (by decide : 0 < 3)
                (k.val - (max a (walkPinningPreviousMarkedTime A.val k)).val)
                (walkPositionAt (by decide : 0 < 3) s k.val (Finset.mem_Icc.mp k.property).2 -
                  walkPositionAt (by decide : 0 < 3) s
                    (max a (walkPinningPreviousMarkedTime A.val k)).val
                    (Nat.le_of_lt_succ (max a (walkPinningPreviousMarkedTime A.val k)).isLt)) /
                (walkCollisionGreenFunction (by decide : 0 < 3)).toReal) / 6 ^ L.val ≤
          DirectedPolymer.renewalMassFunction
            (fun _ g => walkCollisionProbability (by decide : 0 < 3) ((g.val - 1) + 1) /
              (walkCollisionGreenFunction (by decide : 0 < 3)).toReal)
            0 (b.val - a.val) (Nat.zero_le _) *
              (δ + if ((b.val - a.val : ℕ) : ℝ) ≤ ε * (L.val : ℝ) then 1 else 0) := by
  obtain ⟨L0, hlocal⟩ := conditional_first_block_all_span_bound γ hγ hγ1 ε δ hε hδ
  refine ⟨L0, ?_⟩
  intro L hL
  obtain ⟨K, hK, hbound⟩ := hlocal L hL
  refine ⟨K, hK, ?_⟩
  intro a b hab ha
  have havg := average_local_pattern_sum_eq_conditional (by decide : 0 < 3)
    (by decide : 3 ≤ 3) a b hab
    (fun s => walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s {1}
      (by intro k hk; have hk1 := Finset.mem_singleton.mp hk; subst k; simp))
  norm_num only at havg
  rw [havg]
  exact mul_le_mul_of_nonneg_left (hbound a b hab ha)
    (actual_homogeneous_mass_pos (by decide : 0 < 3) (by decide : 3 ≤ 3) (b.val - a.val)).le

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
