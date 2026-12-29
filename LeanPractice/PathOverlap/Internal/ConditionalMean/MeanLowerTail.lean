module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.BlockMeanLower
public import LeanPractice.PathOverlap.Internal.ConditionalMean.TiltedRenewalRatio
public import LeanPractice.PathOverlap.Internal.ConditionalMean.ExponentialMarkov
public import LeanPractice.PathOverlap.Internal.ConditionalMean.CutoffConstants
public import LeanPractice.PathOverlap.Internal.ConditionalMean.PatternLaplace
import Mathlib.Tactic

/-! Assembly of the exact approved conditional-mean lower-tail estimate. -/

open scoped BigOperators Classical
open LeanPractice.PathOverlap.Providers
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- The original conditional renewal law makes a small quadratic mean unlikely
on a macroscopic interval, with one positive cutoff before the block length. -/
theorem conditional_mean_lower_tail (ε ζ : ℝ) (hε : 0 < ε) (hζ : 0 < ζ) :
    ∃ u : ℝ, 0 < u ∧ ∃ L0 : ℕ+, ∀ L : ℕ+, L0 ≤ L →
      ∀ a b : Fin (L.val + 1), ∀ hab : a ≤ b, 1 ≤ a.val →
        ε * (L.val : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) →
        let F : WalkSteps 3 L.val → ℝ :=
          fun s => walkPinningBlockQuadraticForm (by decide : 0 < 3) L s 1 (by simp)
        walkPinningConditionalRenewalExpectation (by decide : 0 < 3) (by decide : 3 ≤ 3)
          a b hab (fun A hA =>
            if walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F ≤
                u * Real.sqrt (Real.log (L.val : ℝ))
              then 1 else 0) ≤ ζ := by
  let q : ℕ → ℝ := fun n => threeDimensionalRenewalGap (n + 1)
  let U : ℕ → ℝ := fun n => DirectedPolymer.renewalMassFunction
    (fun _ g => q (g.val - 1)) 0 n (Nat.zero_le n)
  have hU0 : U 0 = 1 := homogeneous_mass_zero q
  have hUrec (n : ℕ) : U (n + 1) =
      ∑ j ∈ Finset.range (n + 1), threeDimensionalRenewalGap (j + 1) * U (n - j) :=
    homogeneous_mass_recurrence q n
  obtain ⟨C, hC, hratio⟩ := logarithmic_tilt_renewal_ratio_bound U hU0 hUrec
  obtain ⟨θ, u, hθ, hu, hθu, hsmall⟩ := exists_mean_cutoff_constants C ε ζ hC hε hζ
  obtain ⟨Λ, hΛ⟩ := hratio ε θ hε hθ
  refine ⟨u, hu, max Λ 2, ?_⟩
  intro L hL a b hab _ha hspan
  dsimp only
  have hLΛ : Λ ≤ L := (le_max_left _ _).trans hL
  have hL2 : (2 : ℕ+) ≤ L := (le_max_right _ _).trans hL
  have hL2R : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hlog : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith only [hL2R])
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr L.pos
  have hroot : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hLpos
  have habN : a.val ≤ b.val := hab
  have hspanN : ε * (L : ℝ) ≤ ((b.val - a.val : ℕ) : ℝ) := by
    simpa only [Nat.cast_sub habN] using hspan
  have htpos : 0 < b.val - a.val := Nat.cast_pos.mp ((mul_pos hε hLpos).trans_le hspanN)
  let t : ℕ+ := ⟨b.val - a.val, htpos⟩
  have htL : (t : ℕ) ≤ L.val := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ b.isLt)
  let s : ℝ := θ / (Real.sqrt (L : ℝ) * Real.log (L : ℝ))
  have hs : 0 < s := by dsimp only [s]; positivity
  let qs : ℕ → ℝ := fun n => q n * Real.exp (-s * (Real.sqrt ((n : ℝ) + 1) - 1))
  let V : ℕ → ℝ := fun n => DirectedPolymer.renewalMassFunction
    (fun _ g => qs (g.val - 1)) 0 n (Nat.zero_le n)
  have hV0 : V 0 = 1 := homogeneous_mass_zero qs
  have hVrec (n : ℕ) : V (n + 1) = ∑ j ∈ Finset.range (n + 1),
      (threeDimensionalRenewalGap (j + 1) *
        Real.exp (-(θ / (Real.sqrt (L : ℝ) * Real.log (L : ℝ))) *
          (Real.sqrt ((j : ℝ) + 1) - 1))) * V (n - j) :=
    homogeneous_mass_recurrence qs n
  have hVR : V t / U t ≤ C / (ε * θ) := hΛ L hLΛ V hV0 hVrec t hspanN htL
  let F : WalkSteps 3 L.val → ℝ := fun w =>
    walkPinningBlockQuadraticForm (by decide : 0 < 3) L w 1 (by simp)
  let T (A : Finset ↥(Finset.Icc (1 : ℕ) L.val)) (_hA : ∀ k ∈ A, a.val < k.val) : ℝ :=
    ∑ k ∈ A, (Real.sqrt ((k.val - max a.val (walkPinningPreviousMarkedTime A k).val : ℕ) : ℝ) - 1)
  let R : ℝ := (2 * u) * Real.sqrt (L : ℝ) * Real.log (L : ℝ)
  have hconvert (A : Finset ↥(Finset.Icc (1 : ℕ) L.val)) (hA : ∀ k ∈ A, a.val < k.val)
      (hmean : walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F ≤
        u * Real.sqrt (Real.log (L : ℝ))) : T A hA ≤ R := by
    exact reward_le_of_mean_bound (T A hA)
      (walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F) u
      (L : ℝ) (Real.log (L : ℝ)) hLpos hlog (tilted_block_mean_ge_gap_reward L a A hA) hmean
  have hevent :
      walkPinningConditionalRenewalExpectation (by decide : 0 < 3) (by decide : 3 ≤ 3) a b hab
          (fun A hA => if walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F ≤
            u * Real.sqrt (Real.log (L : ℝ)) then 1 else 0) ≤
        walkPinningConditionalRenewalExpectation (by decide : 0 < 3) (by decide : 3 ≤ 3) a b hab
          (fun A hA => if T A hA ≤ R then 1 else 0) := by
    apply conditional_renewal_expectation_mono
    intro A hA
    by_cases hmean : walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F ≤
        u * Real.sqrt (Real.log (L : ℝ))
    · rw [ite_eq_left hmean, ite_eq_left (hconvert A hA hmean)]
    · rw [ite_eq_right hmean]
      exact ite_nonneg (by norm_num) le_rfl
  have hsR : s * R = 1 := by
    dsimp only [s, R]
    field_simp [hroot.ne', hlog.ne']
    nlinarith only [hθu]
  have hlap :
      walkPinningConditionalRenewalExpectation (by decide : 0 < 3) (by decide : 3 ≤ 3) a b hab
        (fun A hA => Real.exp (-s * T A hA)) = V t / U t := by
    have h := conditional_renewal_laplace_eq_mass_ratio (by decide : 0 < 3)
      (by decide : 3 ≤ 3) a b hab s
    simpa only [T, V, U, qs, q, threeDimensionalRenewalGap, t, PNat.mk_coe,
      Nat.cast_add, Nat.cast_one] using h
  change walkPinningConditionalRenewalExpectation (by decide : 0 < 3) (by decide : 3 ≤ 3) a b hab
      (fun A hA => if walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F ≤
        u * Real.sqrt (Real.log (L : ℝ)) then 1 else 0) ≤ ζ
  calc
    _ ≤ walkPinningConditionalRenewalExpectation (by decide : 0 < 3) (by decide : 3 ≤ 3) a b hab
        (fun A hA => if T A hA ≤ R then 1 else 0) := hevent
    _ ≤ Real.exp (s * R) * walkPinningConditionalRenewalExpectation
        (by decide : 0 < 3) (by decide : 3 ≤ 3) a b hab (fun A hA => Real.exp (-s * T A hA)) :=
      conditional_renewal_exponential_markov (by decide) (by decide) a b hab T s R hs.le
    _ = Real.exp 1 * (V t / U t) := by rw [hsR, hlap]
    _ ≤ Real.exp 1 * (C / (ε * θ)) := mul_le_mul_of_nonneg_left hVR (Real.exp_pos 1).le
    _ ≤ ζ := hsmall

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
