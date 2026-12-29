module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.ProperRenewalLower
public import LeanPractice.PathOverlap.Internal.ConditionalMean.ActualDefect
public import LeanPractice.PathOverlap.Internal.ConditionalMean.ExponentialTilt
public import LeanPractice.PathOverlap.Internal.ConditionalMean.BridgeRatioScalar
import Mathlib.Tactic

/-!
# Uniform ratio estimate for the proper and tilted renewal masses

The actual collision gap law is fixed. Its constant is chosen before epsilon,
theta and the time window. The supplied mass sequences must satisfy their
finite recurrences; the literal-pattern producer supplies those applications.
-/

open scoped BigOperators
open LeanPractice.PathOverlap.Providers
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- No independent monotonicity, integrability or missing-mass premise is assumed:
all are produced from the actual kernel and the two finite recurrences. -/
theorem logarithmic_tilt_renewal_ratio_bound (u : ℕ → ℝ) (hu0 : u 0 = 1)
    (hurec : ∀ n, u (n + 1) = ∑ j ∈ Finset.range (n + 1),
      threeDimensionalRenewalGap (j + 1) * u (n - j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε θ : ℝ, 0 < ε → 0 < θ →
      ∃ L₀ : ℕ+, ∀ L : ℕ+, L₀ ≤ L → ∀ v : ℕ → ℝ, v 0 = 1 →
        (∀ n, v (n + 1) = ∑ j ∈ Finset.range (n + 1),
          (threeDimensionalRenewalGap (j + 1) *
            Real.exp (-(θ / (Real.sqrt (L : ℝ) * Real.log (L : ℝ))) *
              (Real.sqrt ((j : ℝ) + 1) - 1))) * v (n - j)) →
        ∀ t : ℕ+, ε * (L : ℝ) ≤ (t : ℝ) → (t : ℕ) ≤ (L : ℕ) →
          v t / u t ≤ C / (ε * θ) := by
  obtain ⟨κ, hκ, hproper⟩ := proper_renewal_inverse_sqrt_lower u hu0 hurec
  obtain ⟨c, hc, hdefect⟩ := actual_logarithmic_tilt_defect_lower
  refine ⟨1 / (κ * c), by positivity, ?_⟩
  intro ε θ hε hθ
  obtain ⟨Λ, hΛ⟩ := hdefect θ hθ
  refine ⟨max Λ 2, ?_⟩
  intro L hL v hv0 hvrec t ht htL
  have hLΛ : Λ ≤ L := (le_max_left _ _).trans hL
  have hL2 : (2 : ℕ+) ≤ L := (le_max_right _ _).trans hL
  have hL2R : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hlogpos : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith only [hL2R])
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr L.pos
  have hrootL : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hLpos
  let K : ℕ → ℝ := fun n => threeDimensionalRenewalGap (n + 1)
  let a : ℝ := θ / (Real.sqrt (L : ℝ) * Real.log (L : ℝ))
  let q : ℕ → ℝ := fun n => K n * Real.exp (-a * (Real.sqrt ((n : ℝ) + 1) - 1))
  have ha : 0 < a := by dsimp only [a]; positivity
  have hKpos (n : ℕ) : 0 < K n := threeDimensionalRenewalGap_pos _ (Nat.succ_pos n)
  have hKs : Summable K := threeDimensionalRenewalGap_summable
  have hKm : (∑' n, K n) = 1 := by
    simpa only [renewalGapTail, Nat.zero_add] using threeDimensionalRenewalGap_tail_zero
  have hKlog (n : ℕ) : K (n + 1) ^ 2 ≤ K n * K (n + 2) :=
    actual_gap_coefficients_log_convex n
  obtain ⟨hqpos, hqs, hqm, hqlog⟩ := square_root_tilt_properties K hKpos hKs hKm hKlog a ha
  have hrec : ∀ n, v (n + 1) = ∑ j ∈ Finset.range (n + 1), q j * v (n - j) := hvrec
  have hvupper := renewal_mass_le_of_defect q v hqpos hqs hqm hqlog hv0 hrec t.val
  have hδ : c * θ / Real.sqrt (L : ℝ) ≤ 1 - ∑' n, q n := hΛ L hLΛ
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr t.pos
  have hrootT : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr htpos
  have hroots : Real.sqrt (t : ℝ) ≤ Real.sqrt (L : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr htL)
  have hu : κ / Real.sqrt (L : ℝ) ≤ u t := by
    calc
      _ = κ * (1 / Real.sqrt (L : ℝ)) := by ring
      _ ≤ κ * (1 / Real.sqrt (t : ℝ)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hrootT hroots) hκ.le
      _ = κ / Real.sqrt (t : ℝ) := by ring
      _ ≤ u t := hproper t.val t.pos
  exact ratio_bound_of_renewal_bounds (u t) (v t) (1 - ∑' n, q n) κ c ε θ
    (L : ℝ) (t : ℝ) hLpos hκ hc hε hθ hu hδ ht hvupper

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
