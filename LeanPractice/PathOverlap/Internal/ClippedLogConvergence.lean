module

public import LeanPractice.PathOverlap.Internal.IidRows
public import LeanPractice.PathOverlap.Internal.SubGaussianConvergence
public import LeanPractice.PathOverlap.Internal.StretchedExponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Fluctuations of logarithms with a disorder cutoff tending to infinity. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal

@[expose] public section

noncomputable def clippingLevel (n : ℕ) : ℝ≥0 :=
  ⟨Real.sqrt (Real.sqrt (n : ℝ)), Real.sqrt_nonneg _⟩

theorem clippingLevel_sq (n : ℕ) : (clippingLevel n : ℝ) ^ 2 = Real.sqrt (n : ℝ) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

theorem clippingLevel_fourth (n : ℕ) : (clippingLevel n : ℝ) ^ 4 = (n : ℝ) := by
  calc
    _ = ((clippingLevel n : ℝ) ^ 2) ^ 2 := by ring
    _ = _ := by rw [clippingLevel_sq, Real.sq_sqrt (Nat.cast_nonneg n)]

theorem clippingLevel_pos {n : ℕ} (hn : 0 < n) : 0 < (clippingLevel n : ℝ) :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))

theorem clippingLevel_eq_rpow (n : ℕ) :
    (clippingLevel n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
  change Real.sqrt (Real.sqrt (n : ℝ)) = _
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

theorem tendsto_clippingLevel_atTop :
    Tendsto (fun n : ℕ => (clippingLevel n : ℝ)) atTop atTop := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    tendsto_natCast_atTop_atTop
  exact h.congr' (Eventually.of_forall fun n => (clippingLevel_eq_rpow n).symm)

noncomputable def clippedLogPartitionAverage {Ω : Type*} {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (n : ℕ) (z : Ω) : ℝ :=
  Real.log (partitionFunction hd β (fun j => clampDisorder (clippingLevel n) (X j z)) n) /
    (n : ℝ)

theorem integrable_clippedLogPartitionAverage {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    {X : (ℕ+ × LatticeSite d) → Ω → ℝ} (hm : ∀ j, Measurable (X j)) (n : ℕ) :
    Integrable (clippedLogPartitionAverage hd β X n) P := by
  have hmL := (measurable_partitionFunction hd β
    (fun j => (measurable_clampDisorder (clippingLevel n)).comp (hm j)) n).log
  have hL : Integrable (fun z => Real.log
      (partitionFunction hd β (fun j => clampDisorder (clippingLevel n) (X j z)) n)) P := by
    apply (integrable_const ((β : ℝ) * (n : ℝ) * (clippingLevel n : ℝ))).mono'
      hmL.aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact abs_log_partitionFunction_le_of_bounded hd β _ _ fun j => abs_clampDisorder_le _ _
  exact hL.div_const n

theorem hasSubgaussianMGF_clippedLogPartitionAverage {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hl : ∀ j, IdentDistrib (X j) id P ν) (n : ℕ) (_hn : 0 < n) :
    HasSubgaussianMGF
      (fun z => clippedLogPartitionAverage hd β X n z -
        ∫ w, clippedLogPartitionAverage hd β X n w ∂P)
      ((2 * β / clippingLevel n) ^ 2) P := by
  let L (z : Ω) := Real.log
    (partitionFunction hd β (fun j => clampDisorder (clippingLevel n) (X j z)) n)
  have hL : HasSubgaussianMGF (fun z => L z - ∫ w, L w ∂P)
      ((n : ℝ≥0) * (2 * β * clippingLevel n) ^ 2) P :=
    hasSubgaussianMGF_clipped_log_partition hd β ν P X hm hi hl (clippingLevel n)
  have h := hL.const_mul (1 / (n : ℝ))
  have hp : (NNReal.mk ((1 / (n : ℝ)) ^ 2) (sq_nonneg _)) *
      ((n : ℝ≥0) * (2 * β * clippingLevel n) ^ 2) =
      (2 * β / clippingLevel n) ^ 2 := by
    apply NNReal.eq
    change (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * (2 * (β : ℝ) * (clippingLevel n : ℝ)) ^ 2) =
      (2 * (β : ℝ) / (clippingLevel n : ℝ)) ^ 2
    rw [← clippingLevel_fourth n]
    field_simp
  have h' : HasSubgaussianMGF (fun z => (1 / (n : ℝ)) * (L z - ∫ w, L w ∂P))
      ((2 * β / clippingLevel n) ^ 2) P := by
    rw [← hp]
    exact h
  apply h'.congr
  apply Eventually.of_forall
  intro z
  change (1 / (n : ℝ)) * (L z - ∫ w, L w ∂P) =
    L z / (n : ℝ) - ∫ w, L w / (n : ℝ) ∂P
  rw [integral_div]
  ring

theorem integral_abs_centered_clippedLogPartitionAverage_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (hβ : 0 < (β : ℝ))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ j, Measurable (X j))
    (hi : iIndepFun X P) (hl : ∀ j, IdentDistrib (X j) id P ν)
    (n : ℕ) (hn : 0 < n) :
    (∫ z, |clippedLogPartitionAverage hd β X n z -
      ∫ w, clippedLogPartitionAverage hd β X n w ∂P| ∂P) ≤
      (4 * Real.exp (1 / 2 : ℝ) * (β : ℝ)) / (clippingLevel n : ℝ) := by
  have hσ : 0 < ((2 * β / clippingLevel n : ℝ≥0) : ℝ) := by
    change 0 < 2 * (β : ℝ) / (clippingLevel n : ℝ)
    exact div_pos (mul_pos (by norm_num) hβ) (clippingLevel_pos hn)
  have h := integral_abs_le_of_subgaussian_sq _ hσ
    (hasSubgaussianMGF_clippedLogPartitionAverage hd β ν P X hm hi hl n hn)
  convert h using 1
  push_cast
  ring

theorem tendsto_integral_abs_centered_clippedLogPartitionAverage {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (hβ : 0 < (β : ℝ))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ j, Measurable (X j))
    (hi : iIndepFun X P) (hl : ∀ j, IdentDistrib (X j) id P ν) :
    Tendsto (fun n : ℕ => ∫ z, |clippedLogPartitionAverage hd β X n z -
      ∫ w, clippedLogPartitionAverage hd β X n w ∂P| ∂P) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun z => abs_nonneg _)
    ((eventually_gt_atTop (0 : ℕ)).mono fun n hn =>
      integral_abs_centered_clippedLogPartitionAverage_le hd β hβ ν P X hm hi hl n hn)
  exact tendsto_const_nhds.div_atTop tendsto_clippingLevel_atTop

theorem ae_tendsto_centered_clippedLogPartitionAverage {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (hβ : 0 < (β : ℝ))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ j, Measurable (X j))
    (hi : iIndepFun X P) (hl : ∀ j, IdentDistrib (X j) id P ν) :
    ∀ᵐ z ∂P, Tendsto (fun n : ℕ => clippedLogPartitionAverage hd β X n z -
      ∫ w, clippedLogPartitionAverage hd β X n w ∂P) atTop (𝓝 0) := by
  apply ae_tendsto_zero_of_summable_tails
  intro ε hε
  have ha : 0 < ε ^ 2 / (8 * (β : ℝ) ^ 2) := by positivity
  have hs := (summable_exp_neg_nat_rpow (ε ^ 2 / (8 * (β : ℝ) ^ 2)) (1 / 2)
    ha (by norm_num)).mul_left 2
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have h := measureReal_abs_ge_le_of_subgaussian
    (hasSubgaussianMGF_clippedLogPartitionAverage hd β ν P X hm hi hl n hn) ε hε.le
  have he : -ε ^ 2 / (2 * (2 * (β : ℝ) / (clippingLevel n : ℝ)) ^ 2) =
      -(ε ^ 2 / (8 * (β : ℝ) ^ 2)) * Real.sqrt (n : ℝ) := by
    rw [← clippingLevel_sq n]
    field_simp
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  change _ ≤ 2 * Real.exp (-(ε ^ 2 / (8 * (β : ℝ) ^ 2)) * (n : ℝ) ^ (1 / 2 : ℝ))
  change _ ≤ 2 * Real.exp (-ε ^ 2 / (2 * (2 * (β : ℝ) / (clippingLevel n : ℝ)) ^ 2)) at h
  simpa only [he, Real.sqrt_eq_rpow] using h

end
end LeanPractice.PathOverlap.Internal
