module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.GapBounds
public import LeanPractice.PathOverlap.Internal.ConditionalMean.FiniteDefect
public import Mathlib.Data.PNat.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# The logarithmic tilt defect for the actual gap law

The positive constant is chosen from the Green function before theta. Only the
integer cutoff depends on theta. Physical gaps remain positive times n+1.
-/

open Filter
open LeanPractice.PathOverlap.Providers
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- The actual tilt removes a fixed constant times theta/sqrt(L) in mass,
eventually for each fixed positive theta, with that constant chosen first. -/
theorem actual_logarithmic_tilt_defect_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ θ : ℝ, 0 < θ → ∃ L₀ : ℕ+, ∀ L : ℕ+, L₀ ≤ L →
      c * θ / Real.sqrt (L : ℝ) ≤
        1 - ∑' n : ℕ, threeDimensionalRenewalGap (n + 1) *
          Real.exp (-(θ / (Real.sqrt (L : ℝ) * Real.log (L : ℝ))) *
            (Real.sqrt ((n : ℝ) + 1) - 1)) := by
  let G := (walkCollisionGreenFunction (by decide : 0 < 3)).toReal
  let D : ℝ := 64 * G
  have hG : 0 < G := walkCollisionGreenFunction_toReal_pos (by decide) (by decide)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨1 / (32 * D), by positivity, ?_⟩
  intro θ hθ
  have hcast : Tendsto (fun L : ℕ+ => (L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  have hev : ∀ᶠ L : ℕ+ in atTop,
      3 ≤ (L : ℕ) ∧ max 4 θ ≤ Real.log (L : ℝ) := by
    filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop (3 : ℕ)),
      hlog.eventually (eventually_ge_atTop (max 4 θ))] with L h3 hl
    exact ⟨h3, hl⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hev
  refine ⟨L₀, ?_⟩
  intro L hL
  obtain ⟨hL3, hLlog⟩ := hL₀ L hL
  have hlog4 : 4 ≤ Real.log (L : ℝ) := (le_max_left _ _).trans hLlog
  have hlogθ : θ ≤ Real.log (L : ℝ) := (le_max_right _ _).trans hLlog
  have hlogpos : 0 < Real.log (L : ℝ) := by linarith only [hlog4]
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr L.pos
  have hsqrt : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hLpos
  let a : ℝ := θ / (Real.sqrt (L : ℝ) * Real.log (L : ℝ))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hsmall : a * Real.sqrt (L : ℝ) ≤ 1 := by
    have heq : a * Real.sqrt (L : ℝ) = θ / Real.log (L : ℝ) := by
      dsimp only [a]
      field_simp [hsqrt.ne']
    rw [heq]
    exact (div_le_one₀ hlogpos).mpr hlogθ
  have hmass : (∑' n : ℕ, threeDimensionalRenewalGap (n + 1)) = 1 := by
    simpa only [renewalGapTail, Nat.zero_add] using threeDimensionalRenewalGap_tail_zero
  have hweighted (n : ℕ) : 1 ≤ D * threeDimensionalRenewalGap (n + 1) *
      (((n : ℝ) + 2) * Real.sqrt ((n : ℝ) + 2)) := by
    have h := three_dimensional_gap_lower_weighted (n + 1)
    simpa only [D, G, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h
  have h := tilt_defect_ge_log_partial_sum (fun n => threeDimensionalRenewalGap (n + 1))
    (fun n => (threeDimensionalRenewalGap_pos (n + 1) (Nat.succ_pos n)).le)
    threeDimensionalRenewalGap_summable hmass D hD hweighted a ha (L : ℕ) hL3 hlog4 hsmall
  have heq : (a / (32 * D)) * Real.log (L : ℝ) =
      (1 / (32 * D)) * θ / Real.sqrt (L : ℝ) := by
    dsimp only [a]
    field_simp [hsqrt.ne', hlogpos.ne', hD.ne']
  rw [heq] at h
  exact h

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
