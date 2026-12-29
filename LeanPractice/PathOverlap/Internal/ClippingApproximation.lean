module

public import LeanPractice.PathOverlap.Internal.ClippedLogConvergence
public import LeanPractice.PathOverlap.Internal.FiniteDisorderBox
public import LeanPractice.PathOverlap.Internal.DisorderClipping
import Mathlib.Tactic.Linarith

/-! Removal of the disorder cutoff in expected absolute error. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal

public section

theorem measurable_abs_sub_clampDisorder (T : ℝ≥0) :
    Measurable (fun x : ℝ => |x - clampDisorder T x|) := by
  simpa only [Real.norm_eq_abs, Pi.sub_apply, id_eq] using
    (measurable_id.sub (measurable_clampDisorder T)).norm

theorem integrable_abs_sub_clampDisorder (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a : ℝ) (ha : 0 < a) (he : Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (T : ℝ≥0) : Integrable (fun x : ℝ => |x - clampDisorder T x|) ν := by
  have hC : Integrable (clampDisorder T) ν := by
    apply (integrable_const (T : ℝ)).mono' (measurable_clampDisorder T).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using abs_clampDisorder_le T x
  exact ((integrable_disorder_id ⟨a, ha, he⟩).sub hC).abs

theorem integral_abs_log_partition_clipping_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a : ℝ) (ha : 0 < a) (he : Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (X j)) (hl : ∀ j, IdentDistrib (X j) id P ν)
    (n : ℕ) (T : ℝ≥0)
    (hlog : Integrable (fun z => Real.log (partitionFunction hd β (fun j => X j z) n)) P) :
    (∫ z, |Real.log (partitionFunction hd β (fun j => X j z) n) -
      Real.log (partitionFunction hd β (fun j => clampDisorder T (X j z)) n)| ∂P) ≤
      (β : ℝ) * (n : ℝ) * (2 * (n : ℝ) + 1) ^ d *
        ((2 / a) * ∫ x : ℝ, Real.exp (a * |x|) ∂ν) * Real.exp (-(a / 2) * (T : ℝ)) := by
  let j (k : ↥(Finset.Icc (1 : ℕ) n)) (x : LatticeSite d) : ℕ+ × LatticeSite d :=
    (⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1⟩, x)
  let C : ℝ := ((2 / a) * ∫ x : ℝ, Real.exp (a * |x|) ∂ν) * Real.exp (-(a / 2) * (T : ℝ))
  let S (z : Ω) := ∑ k : ↥(Finset.Icc (1 : ℕ) n),
    ∑ x ∈ latticeBox d n, |X (j k x) z - clampDisorder T (X (j k x) z)|
  have hδi (r : ℕ+ × LatticeSite d) :
      Integrable (fun z => |X r z - clampDisorder T (X r z)|) P :=
    ((hl r).comp (measurable_abs_sub_clampDisorder T)).integrable_iff.2
      (integrable_abs_sub_clampDisorder ν a ha he T)
  have hδE (r : ℕ+ × LatticeSite d) :
      (∫ z, |X r z - clampDisorder T (X r z)| ∂P) ≤ C :=
    ((hl r).comp (measurable_abs_sub_clampDisorder T)).integral_eq.trans_le
      (integral_abs_sub_clampDisorder_le_exp ν a ha he T)
  have hSi : Integrable S P := integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun x _ => hδi (j k x)
  have hSE : (∫ z, S z ∂P) ≤ (n : ℝ) * (2 * (n : ℝ) + 1) ^ d * C := by
    calc
      _ = ∑ k : ↥(Finset.Icc (1 : ℕ) n),
          ∑ x ∈ latticeBox d n, ∫ z, |X (j k x) z - clampDisorder T (X (j k x) z)| ∂P := by
        rw [show S = _ from rfl, integral_finsetSum _ (fun k _ =>
          integrable_finsetSum _ fun x _ => hδi (j k x))]
        exact Finset.sum_congr rfl fun k _ => integral_finsetSum _ (fun x _ => hδi (j k x))
      _ ≤ ∑ _ : ↥(Finset.Icc (1 : ℕ) n), ∑ _x ∈ latticeBox d n, C :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x _ => hδE (j k x)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul, card_latticeBox, Nat.cast_pow,
          Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        ring
  have hmC := (measurable_partitionFunction hd β
    (fun r => (measurable_clampDisorder T).comp (hm r)) n).log
  have hCi : Integrable (fun z => Real.log
      (partitionFunction hd β (fun r => clampDisorder T (X r z)) n)) P := by
    apply (integrable_const ((β : ℝ) * (n : ℝ) * (T : ℝ))).mono' hmC.aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact abs_log_partitionFunction_le_of_bounded hd β _ _ fun r => abs_clampDisorder_le T _
  calc
    _ ≤ ∫ z, (β : ℝ) * S z ∂P := integral_mono (hlog.sub hCi).abs (hSi.const_mul _)
      fun z => abs_log_partitionFunction_sub_le_box hd β (fun r => X r z)
        (fun r => clampDisorder T (X r z))
    _ = (β : ℝ) * ∫ z, S z ∂P := integral_const_mul _ _
    _ ≤ (β : ℝ) * ((n : ℝ) * (2 * (n : ℝ) + 1) ^ d * C) :=
      mul_le_mul_of_nonneg_left hSE β.coe_nonneg
    _ = _ := by dsimp only [C]; ring

theorem integral_abs_log_partition_average_clipping_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a : ℝ) (ha : 0 < a) (he : Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (X j)) (hl : ∀ j, IdentDistrib (X j) id P ν)
    (n : ℕ) (hn : 0 < n)
    (hlog : Integrable (fun z => Real.log (partitionFunction hd β (fun j => X j z) n)) P) :
    (∫ z, |Real.log (partitionFunction hd β (fun j => X j z) n) / (n : ℝ) -
      clippedLogPartitionAverage hd β X n z| ∂P) ≤
      (β : ℝ) * (2 * (n : ℝ) + 1) ^ d *
        ((2 / a) * ∫ x : ℝ, Real.exp (a * |x|) ∂ν) *
          Real.exp (-(a / 2) * (clippingLevel n : ℝ)) := by
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hf : (fun z => |Real.log (partitionFunction hd β (fun j => X j z) n) / (n : ℝ) -
      clippedLogPartitionAverage hd β X n z|) =
      (fun z => |Real.log (partitionFunction hd β (fun j => X j z) n) -
        Real.log (partitionFunction hd β (fun j => clampDisorder (clippingLevel n) (X j z)) n)| /
        (n : ℝ)) := by
    funext z
    change |(_ : ℝ) / (n : ℝ) - (_ : ℝ) / (n : ℝ)| = _
    rw [← sub_div, abs_div, abs_of_pos hN]
  rw [hf, integral_div]
  apply (div_le_iff₀ hN).2
  exact (integral_abs_log_partition_clipping_le hd β ν a ha he P X hm hl n
    (clippingLevel n) hlog).trans_eq (by ring)

theorem tendsto_integral_abs_log_partition_average_clipping {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a : ℝ) (ha : 0 < a) (he : Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (X j)) (hl : ∀ j, IdentDistrib (X j) id P ν)
    (hlog : ∀ n : ℕ, 0 < n →
      Integrable (fun z => Real.log (partitionFunction hd β (fun j => X j z) n)) P) :
    Tendsto (fun n : ℕ => ∫ z,
      |Real.log (partitionFunction hd β (fun j => X j z) n) / (n : ℝ) -
        clippedLogPartitionAverage hd β X n z| ∂P) atTop (𝓝 0) := by
  let C : ℝ := (2 / a) * ∫ x : ℝ, Real.exp (a * |x|) ∂ν
  have hC : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun x => (Real.exp_pos _).le)
  have hbound (n : ℕ) (hn : 0 < n) :
      (∫ z, |Real.log (partitionFunction hd β (fun j => X j z) n) / (n : ℝ) -
        clippedLogPartitionAverage hd β X n z| ∂P) ≤
        ((β : ℝ) * C * (3 : ℝ) ^ d) * (n : ℝ) ^ d *
          Real.exp (-(a / 2) * (clippingLevel n : ℝ)) := by
    have hN : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hp : (2 * (n : ℝ) + 1) ^ d ≤ (3 : ℝ) ^ d * (n : ℝ) ^ d := by
      rw [← mul_pow]
      gcongr
      linarith only [hN]
    calc
      _ ≤ (β : ℝ) * (2 * (n : ℝ) + 1) ^ d * C *
          Real.exp (-(a / 2) * (clippingLevel n : ℝ)) :=
        integral_abs_log_partition_average_clipping_le hd β ν a ha he P X hm hl n hn (hlog n hn)
      _ ≤ (β : ℝ) * ((3 : ℝ) ^ d * (n : ℝ) ^ d) * C *
          Real.exp (-(a / 2) * (clippingLevel n : ℝ)) := by gcongr
      _ = _ := by ring
  apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun z => abs_nonneg _)
    ((eventually_gt_atTop (0 : ℕ)).mono hbound)
  have h := (tendsto_rpow_mul_exp_neg_rpow (a / 2) (1 / 4) (d : ℝ)
    (half_pos ha) (by norm_num)).comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_apply, Real.rpow_natCast, clippingLevel_eq_rpow, mul_zero, mul_assoc] using
    h.const_mul ((β : ℝ) * C * (3 : ℝ) ^ d)

end
end LeanPractice.PathOverlap.Internal
