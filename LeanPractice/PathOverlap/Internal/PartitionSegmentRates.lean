module

public import LeanPractice.PathOverlap.Internal.ClippedLogConvergence
public import LeanPractice.PathOverlap.Internal.FiniteDisorderBox
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Polynomially many segment indices and the sublinear error rates used in
the growing-cutoff proof. No sharper square-root rate is asserted here. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
@[expose] public section

abbrev PartitionSegmentIndex (d N : ℕ) :=
  Fin (N + 1) × Fin (N + 1) × ↥(latticeBox d N)

theorem zero_mem_latticeBox (d N : ℕ) : (0 : LatticeSite d) ∈ latticeBox d N := by
  apply Fintype.mem_piFinset.mpr
  intro i
  change (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
  exact Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg N), Int.natCast_nonneg N⟩

instance instNonemptyPartitionSegmentIndex (d N : ℕ) : Nonempty (PartitionSegmentIndex d N) :=
  ⟨(0, 0, ⟨0, zero_mem_latticeBox d N⟩)⟩

theorem card_partitionSegmentIndex (d N : ℕ) :
    Fintype.card (PartitionSegmentIndex d N) = (N + 1) ^ 2 * (2 * N + 1) ^ d := by
  simp only [PartitionSegmentIndex, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, card_latticeBox]
  ring

theorem clipped_segment_mgf_exponent_le (β : ℝ) (N : ℕ+) (n : ℕ) (hn : n ≤ N.val) :
    (n : ℝ) * (2 * β * (clippingLevel N.val : ℝ)) ^ 2 *
      ((clippingLevel N.val : ℝ) / (N.val : ℝ)) ^ 2 / 2 ≤ 2 * β ^ 2 := by
  have hN : (0 : ℝ) < N.val := Nat.cast_pos.mpr N.property
  calc
    _ ≤ (N.val : ℝ) * (2 * β * (clippingLevel N.val : ℝ)) ^ 2 *
      ((clippingLevel N.val : ℝ) / (N.val : ℝ)) ^ 2 / 2 := by
      gcongr
    _ = 2 * β ^ 2 * (clippingLevel N.val : ℝ) ^ 4 / (N.val : ℝ) := by field_simp
    _ = _ := by rw [clippingLevel_fourth, mul_div_cancel_right₀ _ hN.ne']

theorem log_card_partitionSegmentIndex_le (d : ℕ) (N : ℕ+) :
    Real.log (2 * (Fintype.card (PartitionSegmentIndex d N.val) : ℝ)) ≤
      Real.log (8 * (3 : ℝ) ^ d) + ((d + 2 : ℕ) : ℝ) * Real.log (N.val : ℝ) := by
  have hN : (1 : ℝ) ≤ N.val := Nat.one_le_cast.mpr N.property
  have hcard : (0 : ℝ) < Fintype.card (PartitionSegmentIndex d N.val) := by
    exact_mod_cast Fintype.card_pos
  have hpoly : 2 * (Fintype.card (PartitionSegmentIndex d N.val) : ℝ) ≤
      (8 * (3 : ℝ) ^ d) * (N.val : ℝ) ^ (d + 2) := by
    rw [card_partitionSegmentIndex]
    push_cast
    calc
      _ ≤ 2 * ((2 * (N.val : ℝ)) ^ 2 * (3 * (N.val : ℝ)) ^ d) := by
        gcongr <;> linarith only [hN]
      _ = _ := by rw [mul_pow, mul_pow, pow_add]; ring
  have hlog := Real.log_le_log (mul_pos (by norm_num) hcard) hpoly
  rw [Real.log_mul (by positivity : (8 * (3 : ℝ) ^ d) ≠ 0)
    (by positivity : (N.val : ℝ) ^ (d + 2) ≠ 0), Real.log_pow] at hlog
  exact hlog

theorem tendsto_log_div_clippingLevel :
    Tendsto (fun N : ℕ+ => Real.log (N.val : ℝ) / (clippingLevel N.val : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have hcast : Tendsto (fun N : ℕ+ => (N.val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  simpa only [Function.comp_def, clippingLevel_eq_rpow] using h.comp hcast

theorem tendsto_log_card_div_clippingLevel (d : ℕ) (β : ℝ) :
    Tendsto (fun N : ℕ+ =>
      (Real.log (2 * (Fintype.card (PartitionSegmentIndex d N.val) : ℝ)) + 2 * β ^ 2) /
        (clippingLevel N.val : ℝ)) atTop (𝓝 (0 : ℝ)) := by
  have hC : Tendsto (fun N : ℕ+ => (Real.log (8 * (3 : ℝ) ^ d) + 2 * β ^ 2) /
      (clippingLevel N.val : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_clippingLevel_atTop.comp tendsto_PNat_val_atTop_atTop)
  have hU := hC.add (tendsto_log_div_clippingLevel.const_mul ((d + 2 : ℕ) : ℝ))
  apply squeeze_zero (fun N => ?_) (fun N => ?_)
    (by simpa only [add_zero, mul_zero] using hU)
  · have hc : (1 : ℝ) ≤ Fintype.card (PartitionSegmentIndex d N.val) := by
      exact_mod_cast Fintype.card_pos
    apply div_nonneg
    · exact add_nonneg (Real.log_nonneg (by linarith only [hc])) (mul_nonneg (by norm_num) (sq_nonneg β))
    · exact (clippingLevel_pos N.property).le
  · rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right
      (by linarith only [log_card_partitionSegmentIndex_le d N]) (clippingLevel_pos N.property).le

theorem card_segment_clipping_factor_le (d : ℕ) (N : ℕ+) :
    (Fintype.card (PartitionSegmentIndex d N.val) : ℝ) * (2 * (N.val : ℝ) + 1) ^ d ≤
      (4 * (3 : ℝ) ^ (2 * d)) * (N.val : ℝ) ^ (2 * d + 2) := by
  have hN : (1 : ℝ) ≤ N.val := Nat.one_le_cast.mpr N.property
  rw [card_partitionSegmentIndex]
  push_cast
  calc
    _ = ((N.val : ℝ) + 1) ^ 2 * (2 * (N.val : ℝ) + 1) ^ (2 * d) := by
      rw [two_mul d, pow_add]; ring
    _ ≤ (2 * (N.val : ℝ)) ^ 2 * (3 * (N.val : ℝ)) ^ (2 * d) := by
      gcongr <;> linarith only [hN]
    _ = _ := by rw [mul_pow, mul_pow, pow_add]; ring

theorem tendsto_segment_clipping_rate (d : ℕ) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ+ => (Fintype.card (PartitionSegmentIndex d N.val) : ℝ) *
      (2 * (N.val : ℝ) + 1) ^ d * Real.exp (-(a / 2) * (clippingLevel N.val : ℝ)))
      atTop (𝓝 (0 : ℝ)) := by
  have hcast : Tendsto (fun N : ℕ+ => (N.val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have h := (tendsto_rpow_mul_exp_neg_rpow (a / 2) (1 / 4) ((2 * d + 2 : ℕ) : ℝ)
    (half_pos ha) (by norm_num)).comp hcast
  have hlim : Tendsto (fun N : ℕ+ => (4 * (3 : ℝ) ^ (2 * d)) * (N.val : ℝ) ^ (2 * d + 2) *
      Real.exp (-(a / 2) * (clippingLevel N.val : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, Real.rpow_natCast, clippingLevel_eq_rpow, mul_zero, mul_assoc] using
      h.const_mul (4 * (3 : ℝ) ^ (2 * d))
  exact squeeze_zero (fun N => by positivity) (fun N =>
    mul_le_mul_of_nonneg_right (card_segment_clipping_factor_le d N) (Real.exp_nonneg _)) hlim

end
end LeanPractice.PathOverlap.Internal
