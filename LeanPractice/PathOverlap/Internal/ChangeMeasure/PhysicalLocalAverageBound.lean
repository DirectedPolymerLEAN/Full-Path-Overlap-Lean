module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.PhysicalLocalSums
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.SelectedLocalAverages
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.LocalAllSpans
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.ActualRenewalBounds
import Mathlib.Tactic

/-! The actual local cutoff and full-path block factorization bound all
internal marked sums. External nonnegative incoming factors are retained. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
open LeanPractice.PathOverlap.Internal.ConditionalMean
open LeanPractice.PathOverlap.Providers
public section

theorem physical_local_averages_eventually_small
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ L0 : ℕ+, ∀ L : ℕ+, L0 ≤ L → ∃ K : ℝ, 0 < K ∧
      ∀ (m : ℕ) (I : Finset ℕ+) (hI : ∀ j ∈ I, j.val ≤ m),
      ∀ a b : I → Fin (L.val + 1), (∀ j, a j ≤ b j) → (∀ j, 1 ≤ (a j).val) →
      ∀ c : I → ℝ, (∀ j, 0 ≤ c j) →
      ∀ w : WalkSteps 3 (m * L.val) → ℕ → ℕ → ℝ,
      (∀ (s : WalkSteps 3 (m * L.val)) (i j : ℕ) (hij : i < j) (hjN : j ≤ m * L.val),
        w s i j = simpleWalkTransitionProbability (by decide : 0 < 3) (j - i)
          (walkPositionAt (by decide : 0 < 3) s j hjN -
            walkPositionAt (by decide : 0 < 3) s i (hij.le.trans hjN)) /
              (walkCollisionGreenFunction (by decide : 0 < 3)).toReal) →
      let o := fun j : I => (j.val.val - 1) * L.val
      (∑ s : WalkSteps 3 (m * L.val),
        walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s I
          (fun j hj => Nat.mul_le_mul_right L.val (hI j hj)) *
        ∑ B : (j : I) → ↥((Finset.Ioo (o j + (a j).val) (o j + (b j).val)).powerset),
          ∏ j : I, c j * (if o j + (a j).val = o j + (b j).val then 1 else
            finiteChainWeight (w s) (o j + (a j).val) (insert (o j + (b j).val) (B j).val))) /
              (6 : ℝ) ^ (m * L.val) ≤
        ∏ j : I, c j * DirectedPolymer.renewalMassFunction
          (fun _ g => threeDimensionalRenewalGap g.val)
          0 ((b j).val - (a j).val) (Nat.zero_le _) *
            (δ + if (((b j).val - (a j).val : ℕ) : ℝ) ≤ ε * (L.val : ℝ) then 1 else 0) := by
  obtain ⟨L0, hlocal⟩ := conditional_first_block_all_span_bound γ hγ hγ1 ε δ hε hδ
  refine ⟨L0, ?_⟩
  intro L hL
  obtain ⟨K, hK, hbound⟩ := hlocal L hL
  refine ⟨K, hK, ?_⟩
  intro m I hI a b hab ha c hc w hW o
  let C := fun j : I => {A : Finset ↥(Finset.Icc (1 : ℕ) L.val) //
    (∀ k ∈ A, (a j).val < k.val ∧ k.val ≤ (b j).val) ∧
      max (a j).val (A.sup (fun k => k.val)) = (b j).val}
  let T (s : WalkSteps 3 (m * L.val)) (j : I) (A : C j) : ℝ :=
    ∏ k ∈ A.val, simpleWalkTransitionProbability (by decide : 0 < 3)
      ((o j + k.val) - (o j + (max (a j) (walkPinningPreviousMarkedTime A.val k)).val))
      (walkPositionAt (by decide : 0 < 3) s (o j + k.val) (by
          have hb := block_end_le_of_label_le L j.val (hI j.val j.property)
          change o j + L.val ≤ m * L.val at hb
          have hk := (Finset.mem_Icc.mp k.property).2
          omega) -
        walkPositionAt (by decide : 0 < 3) s
          (o j + (max (a j) (walkPinningPreviousMarkedTime A.val k)).val)
          (by
            have hb := block_end_le_of_label_le L j.val (hI j.val j.property)
            change o j + L.val ≤ m * L.val at hb
            have hp := (max (a j) (walkPinningPreviousMarkedTime A.val k)).isLt
            omega)) / (walkCollisionGreenFunction (by decide : 0 < 3)).toReal
  let F (s : WalkSteps 3 L.val) : ℝ :=
    walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s {1}
      (by intro k hk; have hk1 := Finset.mem_singleton.mp hk; subst k; simp)
  let u (j : I) : ℝ := DirectedPolymer.renewalMassFunction
    (fun _ g => threeDimensionalRenewalGap g.val) 0 ((b j).val - (a j).val) (Nat.zero_le _)
  let φ (j : I) : ℝ := walkPinningConditionalRenewalExpectation
    (by decide : 0 < 3) (by decide : 3 ≤ 3) (a j) (b j) (hab j)
      (fun A hA => walkPinningTiltedExpectation (by decide : 0 < 3) (a j) A hA F)
  let Z (s : WalkSteps 3 (m * L.val)) : ℝ :=
    walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s I
      (fun j hj => Nat.mul_le_mul_right L.val (hI j hj)) *
      ∑ A : (j : I) → C j, ∏ j : I, T s j (A j)
  have hid (s : WalkSteps 3 (m * L.val)) := physical_internal_sum_eq_local_pattern_sum
    (by decide : 0 < 3) L I hI a b hab s (w s) (hW s) c
  dsimp only at hid
  have havg := average_selected_local_pattern_sums (by decide : 0 < 3)
    (by decide : 3 ≤ 3) L K γ hγ hγ1 I hI a b hab
  norm_num only at havg
  simp_rw [← actual_renewal_mass_eq_collision_form] at havg
  have hΦ (j : I) : 0 ≤ φ j := by
    apply conditional_renewal_expectation_nonneg (by decide : 0 < 3)
      (by decide : 3 ≤ 3) (a j) (b j) (hab j)
    intro A hA
    exact tilted_expectation_nonneg (by decide : 0 < 3) (a j) A hA F
      (fun s => walkPinningChangeWeight_nonneg (by decide : 0 < 3) L K γ hγ hγ1 s {1} _)
  have hprod : (∏ j : I, u j * φ j) ≤
      ∏ j : I, u j * (δ + if (((b j).val - (a j).val : ℕ) : ℝ) ≤ ε * (L.val : ℝ) then 1 else 0) := by
    apply Finset.prod_le_prod₀
    · intro j _
      exact mul_nonneg (actual_renewal_mass_nonneg _) (hΦ j)
    · intro j _
      exact mul_le_mul_of_nonneg_left (hbound (a j) (b j) (hab j) (ha j))
        (actual_renewal_mass_nonneg _)
  calc
    _ = (∏ j : I, c j) * ((∑ s : WalkSteps 3 (m * L.val), Z s) / (6 : ℝ) ^ (m * L.val)) := by
      rw [← mul_div_assoc, Finset.mul_sum]
      apply congrArg (fun t : ℝ => t / (6 : ℝ) ^ (m * L.val))
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [Z]
      calc
        _ = walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s I
            (fun j hj => Nat.mul_le_mul_right L.val (hI j hj)) *
            ((∏ j : I, c j) * ∑ A : (j : I) → C j, ∏ j : I, T s j (A j)) :=
          congrArg (fun t : ℝ => walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s I
            (fun j hj => Nat.mul_le_mul_right L.val (hI j hj)) * t) (hid s)
        _ = _ := by ring
    _ = (∏ j : I, c j) * ∏ j : I, u j * φ j :=
      congrArg (fun t : ℝ => (∏ j : I, c j) * t) havg
    _ ≤ (∏ j : I, c j) *
        ∏ j : I, u j * (δ + if (((b j).val - (a j).val : ℕ) : ℝ) ≤ ε * (L.val : ℝ) then 1 else 0) :=
      mul_le_mul_of_nonneg_left hprod (Finset.prod_nonneg (fun j _ => hc j))
    _ = _ := by simp only [Finset.prod_mul_distrib]; ring

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
