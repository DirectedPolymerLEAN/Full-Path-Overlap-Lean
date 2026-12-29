module

public import LeanPractice.PathOverlap.Internal.RenewalDecay.CountEstimate
public import LeanPractice.PathOverlap.Internal.RenewalDecay.ScalarLimits

/-! Decay of the actual renewal-count expectation from the gap tail assumption.

The tail assumption implies a finite fractional gap moment. Splitting according
as the first m gaps do or do not fit before N gives the count bound. Choosing
m = floor(N^δ₃), with δ₁ < δ₃ < δ₂, makes both weighted terms tend to zero.
-/

open Filter MeasureTheory
open LeanPractice.PathOverlap.Internal.RenewalComparison

namespace LeanPractice.PathOverlap.Internal.RenewalDecay
public section

theorem count_laplace_transform_decay
    (K : PMF ℕ+) (p b : ℝ) (hp : 2 ≤ p) (hb : 0 < b)
    (hK : Tendsto
      (fun n : ℕ+ => (K n).toReal * Real.rpow (n : ℝ) p)
      atTop (nhds b))
    (c δ₁ δ₂ : ℝ) (hc : 0 < c)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < 1) :
    Tendsto
      (fun N : ℕ+ =>
        Real.rpow (N : ℝ) (1 - δ₂) *
          renewalCountLaplaceTransform K
            (c * Real.rpow (N : ℝ) (-δ₁)) (N : ℕ))
      atTop (nhds 0) := by
  let : MeasurableSpace ℕ+ := ⊤
  obtain ⟨δ₃, q, hδ₁₃, hδ₃₂, hq0, hq1, hneg⟩ :=
    exists_decay_exponents δ₁ δ₂ hδ₁ hδ₁₂ hδ₂
  have hδ₃0 : 0 < δ₃ := hδ₁.trans hδ₁₃
  have hδ₃1 : δ₃ < 1 := hδ₃₂.trans hδ₂
  have hi : Integrable (fun n : ℕ+ => (n : ℝ) ^ q) K.toMeasure := by
    simpa only [Real.rpow_eq_pow] using
      integrable_gap_fractional_power K p b q hp hb hK hq1
  let B : ℝ := ∫ n : ℕ+, (n : ℝ) ^ q ∂K.toMeasure
  have hB : 0 ≤ B := integral_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n.val) q)
  have hlim := weighted_threshold_bound_tendsto B c δ₁ δ₂ δ₃ q
    hB hc hδ₃0 hδ₃1 hδ₁₃ hneg
  simp only [Real.rpow_eq_pow]
  apply squeeze_zero'
    (Filter.Eventually.of_forall (fun N => mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg N.val) _) (renewal_count_transform_nonneg K _ N.val)))
    ?_ hlim
  filter_upwards [eventually_count_threshold δ₃ hδ₃0 hδ₃1] with N hNfloor
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg N.val) _)
  exact renewal_count_transform_le_gap_moment K (c * (N : ℝ) ^ (-δ₁)) q
    (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg N.val) _)) hq0 hq1.le
    N.val ⌊(N : ℝ) ^ δ₃⌋₊ N.pos hNfloor.2.1 hi

end
end LeanPractice.PathOverlap.Internal.RenewalDecay
