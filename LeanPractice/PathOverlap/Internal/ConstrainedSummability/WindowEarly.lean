module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.WindowMoments
public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.WindowScalars

/-! The early part of the finite-window estimate4.25 of Birkner--Sun (2010).
The ceiling cutoff is explicit and the empty-renewal term is included. -/

open scoped BigOperators Classical
open Filter
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem early_moment_sum_eventually_le {d : ℕ} (hd : 0 < d) (hd4 : 4 ≤ d) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ L : ℕ+ in atTop,
      (∑ i ∈ Finset.range (TimeWindow.lowerEndpoint (3 / 4 : ℝ) L : ℕ),
        ((∑ s : WalkSteps d i,
          Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd
            (Nat.le_trans (Nat.le_succ 3) hd4) (1 + (L : ℝ)⁻¹) s) ((9 : ℝ) / 10)) /
              (2 * (d : ℝ)) ^ i) *
        Real.rpow ((L.val - i : ℕ) : ℝ) (-(4 / 5 : ℝ))) ≤
          D * (L : ℝ) ^ (-(1 / 20 : ℝ)) := by
  obtain ⟨B, hB, hbound⟩ := uniform_moment_bound hd hd4
  let D : ℝ := 2 * B * (2⁻¹ : ℝ) ^ (-(4 / 5 : ℝ))
  refine ⟨D, mul_pos (mul_pos zero_lt_two hB)
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) _), ?_⟩
  filter_upwards [hbound, half_scale_eventually] with L hBL hhalf
  simp only [Real.rpow_eq_pow] at hBL ⊢
  let A : ℕ → ℝ := fun i =>
    (∑ s : WalkSteps d i,
      (walkPinningRenewalConstrainedPartitionFunction hd
        (Nat.le_trans (Nat.le_succ 3) hd4) (1 + (L : ℝ)⁻¹) s) ^ ((9 : ℝ) / 10)) /
          (2 * (d : ℝ)) ^ i
  let m : ℕ := (TimeWindow.lowerEndpoint (3 / 4 : ℝ) L : ℕ)
  have hmL : m ≤ (L : ℕ) := lower_endpoint_le_self L
  have hm : (m : ℝ) ≤ 2 * (L : ℝ) ^ (3 / 4 : ℝ) := lower_endpoint_le_twice_power L
  have hL : (0 : ℝ) < (L : ℝ) := by positivity
  have hB0 : 0 ≤ B := hB.le
  have hsum : (∑ i ∈ Finset.range m,
      A i * ((L.val - i : ℕ) : ℝ) ^ (-(4 / 5 : ℝ))) ≤
        (m : ℝ) * (B * ((L : ℝ) / 2) ^ (-(4 / 5 : ℝ))) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range m, B * ((L : ℝ) / 2) ^ (-(4 / 5 : ℝ)) := by
        apply Finset.sum_le_sum
        intro i hi
        have him : i < m := Finset.mem_range.mp hi
        have hiL : i < L.val := Nat.lt_of_lt_of_le him hmL
        have hiPow := early_index_lt_power L i him
        have hbase : (L : ℝ) / 2 ≤ ((L.val - i : ℕ) : ℝ) := by
          rw [Nat.cast_sub hiL.le]
          linarith only [hhalf, hiPow]
        apply mul_le_mul (hBL i hiL.le)
          (Real.rpow_le_rpow_of_nonpos (div_pos hL zero_lt_two) hbase (by norm_num))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) hB0
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change (∑ i ∈ Finset.range m,
    A i * ((L.val - i : ℕ) : ℝ) ^ (-(4 / 5 : ℝ))) ≤ _
  calc
    _ ≤ (m : ℝ) * (B * ((L : ℝ) / 2) ^ (-(4 / 5 : ℝ))) := hsum
    _ ≤ (2 * (L : ℝ) ^ (3 / 4 : ℝ)) *
        (B * ((L : ℝ) / 2) ^ (-(4 / 5 : ℝ))) :=
      mul_le_mul_of_nonneg_right hm
        (mul_nonneg hB0 (Real.rpow_nonneg (div_nonneg hL.le zero_le_two) _))
    _ = D * ((L : ℝ) ^ (3 / 4 : ℝ) * (L : ℝ) ^ (-(4 / 5 : ℝ))) := by
      rw [show (L : ℝ) / 2 = (L : ℝ) * 2⁻¹ from div_eq_mul_inv _ _,
        Real.mul_rpow hL.le (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      dsimp only [D]
      ring
    _ = D * (L : ℝ) ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_add hL]
      norm_num

theorem early_moment_sum_eventually_lt {d : ℕ} (hd : 0 < d) (hd4 : 4 ≤ d)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℕ+ in atTop,
      (∑ i ∈ Finset.range (TimeWindow.lowerEndpoint (3 / 4 : ℝ) L : ℕ),
        ((∑ s : WalkSteps d i,
          Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd
            (Nat.le_trans (Nat.le_succ 3) hd4) (1 + (L : ℝ)⁻¹) s) ((9 : ℝ) / 10)) /
              (2 * (d : ℝ)) ^ i) *
        Real.rpow ((L.val - i : ℕ) : ℝ) (-(4 / 5 : ℝ))) < η := by
  obtain ⟨D, _hD, hbound⟩ := early_moment_sum_eventually_le hd hd4
  have hlimit : Tendsto (fun L : ℕ+ => D * (L : ℝ) ^ (-(1 / 20 : ℝ)))
      atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 20 : ℝ))).comp
        RenewalDecay.positive_horizon_tendsto).const_mul D
  filter_upwards [hbound, hlimit.eventually (eventually_lt_nhds hη)] with L hL hsmall
  exact hL.trans_lt hsmall

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
