module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.LocalTail
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.LocalScalars
public import Drafts.PathOverlap.Frozen.WalkPinningConditionalMeanLowerTail
public import Drafts.PathOverlap.Frozen.WalkPinningConditionalVarianceBound

/-! One cutoff for every long interval of the same physical block. The actual
approved Mean, Variance and square-moment producers are consumed here. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Providers
public section

theorem conditional_first_block_cutoff_eventually_small
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ L0 : ℕ+, ∀ L : ℕ+, L0 ≤ L →
      ∃ K : ℝ, 0 < K ∧ ∀ a b : Fin (L.val + 1), ∀ hab : a ≤ b,
        1 ≤ a.val → ε * (L.val : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) →
        walkPinningConditionalRenewalExpectation (by decide : 0 < 3) (by decide : 3 ≤ 3)
          a b hab (fun A hA => walkPinningTiltedExpectation (by decide : 0 < 3) a A hA
            (fun s => walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s {1}
              (by intro k hk; have hk1 := Finset.mem_singleton.mp hk; subst k; simp))) ≤ δ := by
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨u, hu, LM, hM⟩ := walk_pinning_conditional_mean_lower_tail ε (δ / 3) hε hδ3
  obtain ⟨CV, _hCV, hV⟩ := walk_pinning_conditional_variance_bound ε hε
  obtain ⟨CF, _hCF, hF⟩ := uniform_walk_pinning_block_quadratic_second_moment 3 (by decide)
  let v : ℝ := u / 2
  have hv : 0 < v := by dsimp only [v]; positivity
  let α : ℝ := (1 - γ) / γ
  have hα : 0 < α := div_pos (sub_pos.mpr hγ1) hγ
  obtain ⟨LS, hS⟩ := local_cutoff_errors_eventually_small v CF CV α δ hα hδ
  refine ⟨max LM LS, ?_⟩
  intro L hL
  have hLM : LM ≤ L := (le_max_left _ _).trans hL
  have hLS : LS ≤ L := (le_max_right _ _).trans hL
  obtain ⟨hL4, htL, hvL⟩ := hS L hLS
  have hL1 : 1 < L.val := by omega
  have hL1R : (1 : ℝ) < L := by exact_mod_cast hL1
  have hlog : 0 < Real.log (L : ℝ) := Real.log_pos hL1R
  let K : ℝ := v * Real.sqrt (Real.log (L : ℝ))
  let T : ℝ := u * Real.sqrt (Real.log (L : ℝ))
  let F : WalkSteps 3 L.val → ℝ := fun s =>
    walkPinningBlockQuadraticForm (by decide : 0 < 3) L s 1 (by simp)
  have hK : 0 < K := mul_pos hv (Real.sqrt_pos.mpr hlog)
  have hTK : T - K = K := by dsimp only [T, K, v]; ring
  have hKT : K < T := sub_pos.mp (by rw [hTK]; exact hK)
  have hI : ∀ k ∈ ({1} : Finset ℕ+), k.val * L.val ≤ L.val := by
    intro k hk
    have hk1 := Finset.mem_singleton.mp hk
    subst k
    simp
  refine ⟨K, hK, ?_⟩
  intro a b hab ha hspan
  have hmean : walkPinningConditionalRenewalExpectation
      (by decide : 0 < 3) (by decide : 3 ≤ 3) a b hab
      (fun A hA => if walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F ≤ T then 1 else 0) ≤ δ / 3 := by
    simpa only [F, T] using hM L hLM a b hab ha hspan
  have hvar : walkPinningConditionalRenewalExpectation
      (by decide : 0 < 3) (by decide : 3 ≤ 3) a b hab
      (fun A hA => walkPinningTiltedExpectation (by decide : 0 < 3) a A hA
        (fun s => (F s - walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F) ^ (2 : ℕ))) ≤
        CV * (Real.log (L : ℝ)) ^ (3 / 4 : ℝ) := by
    simpa only [F, Real.rpow_eq_pow] using hV L hL1 a b hab ha hspan
  have htail : walkPinningChangeEpsilon (by decide : 0 < 3) L K γ hγ hγ1 ≤ δ / 3 :=
    (change_epsilon_le_square_moment (by decide : 0 < 3) L γ hγ hγ1 K CF hK (hF L)).trans htL
  have hvarsmall : walkPinningConditionalRenewalExpectation
      (by decide : 0 < 3) (by decide : 3 ≤ 3) a b hab
      (fun A hA => walkPinningTiltedExpectation (by decide : 0 < 3) a A hA
        (fun s => (F s - walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F) ^ (2 : ℕ))) /
        (T - K) ^ (2 : ℕ) ≤ δ / 3 := by
    rw [hTK]
    exact (div_le_div_of_nonneg_right hvar (sq_nonneg K)).trans hvL
  have hsplit := conditional_change_weight_le_mean_event_variance
    (by decide : 0 < 3) (by decide : 3 ≤ 3) L a b hab K γ T hγ hγ1 hKT hI
  dsimp only at hsplit
  calc
    _ ≤ _ := hsplit
    _ ≤ δ / 3 + δ / 3 + δ / 3 := add_le_add (add_le_add htail hmean) hvarsmall
    _ = δ := by ring

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
