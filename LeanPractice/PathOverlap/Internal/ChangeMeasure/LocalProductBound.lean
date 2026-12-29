module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.LocalBlockBound
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.ActualRenewalBounds
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.SelectedAveraging
import Mathlib.Tactic

/-! One common cutoff bounds the full-path average of every finite family of
actual local constrained sums. Omitted physical blocks have factor one. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem local_pattern_products_eventually_small
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ L0 : ℕ+, ∀ L : ℕ+, L0 ≤ L →
      ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) (I : Finset ℕ+) (hI : ∀ j ∈ I, j.val ≤ m),
        ∀ a b : I → Fin (L.val + 1), (∀ j, a j ≤ b j) → (∀ j, 1 ≤ (a j).val) →
        let e : I → Fin m := fun j => ⟨j.val.val - 1, by
          have hj := j.val.pos
          have hm := hI j.val j.property
          omega⟩
        let H := fun (j : I) (u : WalkSteps 3 L.val) =>
          walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 u {1}
            (by intro k hk; have hk1 := Finset.mem_singleton.mp hk; subst k; simp) *
          ∑ A : {A : Finset ↥(Finset.Icc (1 : ℕ) L.val) //
              (∀ k ∈ A, (a j).val < k.val ∧ k.val ≤ (b j).val) ∧
                max (a j).val (A.sup (fun k => k.val)) = (b j).val},
            ∏ k ∈ A.val, simpleWalkTransitionProbability (by decide : 0 < 3)
              (k.val - (max (a j) (walkPinningPreviousMarkedTime A.val k)).val)
              (walkPositionAt (by decide : 0 < 3) u k.val (Finset.mem_Icc.mp k.property).2 -
                walkPositionAt (by decide : 0 < 3) u
                  (max (a j) (walkPinningPreviousMarkedTime A.val k)).val
                  (Nat.le_of_lt_succ (max (a j) (walkPinningPreviousMarkedTime A.val k)).isLt)) /
                (walkCollisionGreenFunction (by decide : 0 < 3)).toReal
        (∑ s : WalkSteps 3 (m * L.val),
          ∏ j : I, H j (fun k => s (finProdFinEquiv (e j, k)))) / (6 : ℝ) ^ (m * L.val) ≤
          ∏ j : I, DirectedPolymer.renewalMassFunction
            (fun _ g => Providers.threeDimensionalRenewalGap g.val)
            0 ((b j).val - (a j).val) (Nat.zero_le _) *
              (δ + if (((b j).val - (a j).val : ℕ) : ℝ) ≤ ε * (L.val : ℝ) then 1 else 0) := by
  obtain ⟨L0, hlocal⟩ := local_pattern_sum_eventually_small γ hγ hγ1 ε δ hε hδ
  refine ⟨L0, ?_⟩
  intro L hL
  obtain ⟨K, hK, hbound⟩ := hlocal L hL
  refine ⟨K, hK, ?_⟩
  intro m I hI a b hab ha e H
  have havg := average_selected_physical_block_functions (by decide : 0 < 3) L I hI H
  norm_num only at havg
  rw [havg]
  apply Finset.prod_le_prod₀
  · intro j _
    apply div_nonneg _ (pow_nonneg (by norm_num) _)
    apply Finset.sum_nonneg
    intro u _
    dsimp only [H]
    apply mul_nonneg (walkPinningChangeWeight_nonneg (by decide : 0 < 3) L K γ hγ hγ1 u {1} _)
    apply Finset.sum_nonneg
    intro A _
    apply Finset.prod_nonneg
    intro k _
    exact div_nonneg (simpleWalkTransitionProbability_nonneg (by decide : 0 < 3) _ _)
      ENNReal.toReal_nonneg
  · intro j _
    rw [actual_renewal_mass_eq_collision_form]
    exact hbound (a j) (b j) (hab j) (ha j)

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
