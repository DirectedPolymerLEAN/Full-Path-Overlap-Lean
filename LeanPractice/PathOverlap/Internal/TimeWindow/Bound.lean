module

public import LeanPractice.PathOverlap.Internal.TimeWindow.Scalars
public import LeanPractice.PathOverlap.Internal.TimeWindow.Monotonicity

/-! A single nonnegative renewal-count majorant for every horizon in the window. -/

namespace LeanPractice.PathOverlap.Internal.TimeWindow
public section

theorem count_window_comparison (K : PMF ℕ+) (a c : ℝ)
    (ha : 0 < a) (hc : 0 ≤ c) (L : ℕ+) (N : ℕ)
    (hN : (L : ℝ) ^ a ≤ (N : ℝ)) :
    renewalCountLaplaceTransform K (c * (L : ℝ) ^ (-(1 / 2 : ℝ))) N ≤
      renewalCountLaplaceTransform K
        (c * (lowerEndpoint a L : ℝ) ^ (-(1 / (2 * a)))) (lowerEndpoint a L : ℕ) := by
  calc
    _ ≤ renewalCountLaplaceTransform K
        (c * (lowerEndpoint a L : ℝ) ^ (-(1 / (2 * a)))) N :=
      count_transform_antitone_penalty K N (endpoint_penalty_le a c ha hc L)
    _ ≤ _ := RenewalComparison.renewal_count_transform_antitone K _
      (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (lower_endpoint_le a L N hN)

theorem scaled_count_window_bound (K : PMF ℕ+) (C a s γ r c : ℝ)
    (ha : 0 < a) (hs : 0 ≤ s) (hγ : 0 < γ) (hc : 0 ≤ c)
    (hr : r * γ = s / a) (L : ℕ+) (N : ℕ)
    (hN : (L : ℝ) ^ a ≤ (N : ℝ)) :
    (L : ℝ) ^ s *
        (Real.exp C * (renewalCountLaplaceTransform K
          (c * (L : ℝ) ^ (-(1 / 2 : ℝ))) N) ^ γ) ≤
      Real.exp C *
        ((lowerEndpoint a L : ℝ) ^ r *
          renewalCountLaplaceTransform K
            (c * (lowerEndpoint a L : ℝ) ^ (-(1 / (2 * a))))
            (lowerEndpoint a L : ℕ)) ^ γ := by
  have hM : (0 : ℝ) < (lowerEndpoint a L : ℝ) :=
    Nat.cast_pos.mpr (lowerEndpoint a L).pos
  have hweight : (L : ℝ) ^ s ≤ ((lowerEndpoint a L : ℝ) ^ r) ^ γ := by
    calc
      _ ≤ (lowerEndpoint a L : ℝ) ^ (s / a) := endpoint_weight_le a s ha hs L
      _ = _ := by rw [← Real.rpow_mul hM.le, hr]
  have hcount := count_window_comparison K a c ha hc L N hN
  have hcount0 := RenewalComparison.renewal_count_transform_nonneg K
    (c * (L : ℝ) ^ (-(1 / 2 : ℝ))) N
  have hcountM0 := RenewalComparison.renewal_count_transform_nonneg K
    (c * (lowerEndpoint a L : ℝ) ^ (-(1 / (2 * a)))) (lowerEndpoint a L : ℕ)
  calc
    _ = Real.exp C * ((L : ℝ) ^ s * (renewalCountLaplaceTransform K
        (c * (L : ℝ) ^ (-(1 / 2 : ℝ))) N) ^ γ) := by ring
    _ ≤ Real.exp C * (((lowerEndpoint a L : ℝ) ^ r) ^ γ *
        (renewalCountLaplaceTransform K
          (c * (lowerEndpoint a L : ℝ) ^ (-(1 / (2 * a))))
          (lowerEndpoint a L : ℕ)) ^ γ) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos C).le
      exact mul_le_mul hweight (Real.rpow_le_rpow hcount0 hcount hγ.le)
        (Real.rpow_nonneg hcount0 γ)
        (Real.rpow_nonneg (Real.rpow_nonneg hM.le r) γ)
    _ = _ := by rw [Real.mul_rpow (Real.rpow_nonneg hM.le r) hcountM0]

end
end LeanPractice.PathOverlap.Internal.TimeWindow
