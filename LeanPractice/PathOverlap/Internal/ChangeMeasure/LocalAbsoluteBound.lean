module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.LocalChains
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.LocalBlockBound
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.ActualRenewalBounds

/-! The already proved local full-block estimate in absolute-chain notation.
The supplied weight is required to be the literal actual transition formula
on increasing times; its values elsewhere are never used. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
public section

theorem local_absolute_chain_sum_eventually_small
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ L0 : ℕ+, ∀ L : ℕ+, L0 ≤ L →
      ∃ K : ℝ, 0 < K ∧
        ∀ w : WalkSteps 3 L.val → ℕ → ℕ → ℝ,
        (∀ (s : WalkSteps 3 L.val) (i j : ℕ) (hij : i < j) (hjL : j ≤ L.val),
          w s i j = simpleWalkTransitionProbability (by decide : 0 < 3) (j - i)
            (walkPositionAt (by decide : 0 < 3) s j hjL -
              walkPositionAt (by decide : 0 < 3) s i (hij.le.trans hjL)) /
                (walkCollisionGreenFunction (by decide : 0 < 3)).toReal) →
        ∀ a b : Fin (L.val + 1), a ≤ b → 1 ≤ a.val →
          (∑ s : WalkSteps 3 L.val,
            walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s {1}
              (by intro k hk; have hk1 := Finset.mem_singleton.mp hk; subst k; simp) *
            ∑ B ∈ (Finset.Ioo a.val b.val).powerset,
              if a.val = b.val then 1 else finiteChainWeight (w s) a.val (insert b.val B)) /
                6 ^ L.val ≤
          DirectedPolymer.renewalMassFunction
            (fun _ g => Providers.threeDimensionalRenewalGap g.val)
            0 (b.val - a.val) (Nat.zero_le _) *
              (δ + if ((b.val - a.val : ℕ) : ℝ) ≤ ε * (L.val : ℝ) then 1 else 0) := by
  obtain ⟨L0, hlocal⟩ := local_pattern_sum_eventually_small γ hγ hγ1 ε δ hε hδ
  refine ⟨L0, ?_⟩
  intro L hL
  obtain ⟨K, hK, hbound⟩ := hlocal L hL
  refine ⟨K, hK, ?_⟩
  intro w hW a b hab ha
  have hsum (s : WalkSteps 3 L.val) := internal_chain_sum_eq_source_transition_sum
    (by decide : 0 < 3) s (w s) (hW s) a b hab
  simp_rw [hsum]
  rw [actual_renewal_mass_eq_collision_form]
  exact hbound a b hab ha

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
