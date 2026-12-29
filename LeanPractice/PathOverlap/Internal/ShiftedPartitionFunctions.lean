module

public import LeanPractice.PathOverlap.Internal.IntervalDisorderBasics
public import LeanPractice.PathOverlap.Internal.PathConcatenation
public import LeanPractice.PathOverlap.Internal.IidFreeEnergy
public import LeanPractice.PathOverlap.Internal.ClippingApproximation

/-! Time-and-space translation of iid fields, integrable shifted logarithms,
and exact applications of the previously proved cutoff and concentration bounds.
No normalization of the clipped disorder law is used. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem identDistrib_shifted_disorder_field {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun X P)
    (hl : ∀ j, IdentDistrib (X j) id P ν) (v : ℕ) (x : LatticeSite d) :
    IdentDistrib (fun z j => X (shiftIndex v x j) z) (fun z j => X j z) P P :=
  identDistrib_iid_common_law ν P P (fun j z => X (shiftIndex v x j) z) X
    (hi.precomp (shiftIndex_injective v x)) hi (fun j => hl (shiftIndex v x j)) hl

theorem integral_shifted_log_partition {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun X P)
    (hl : ∀ j, IdentDistrib (X j) id P ν) (v n : ℕ) (x : LatticeSite d) :
    (∫ z, Real.log (partitionFunction hd β (fun j => X (shiftIndex v x j) z) n) ∂P) =
      ∫ z, Real.log (partitionFunction hd β (fun j => X j z) n) ∂P := by
  have hm : Measurable (fun η : (ℕ+ × LatticeSite d) → ℝ =>
      Real.log (partitionFunction hd β η n)) :=
    (measurable_partitionFunction hd β (fun j => measurable_pi_apply j) n).log
  exact ((identDistrib_shifted_disorder_field ν P X hi hl v x).comp hm).integral_eq

theorem integral_shifted_clipped_log_partition {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun X P)
    (hl : ∀ j, IdentDistrib (X j) id P ν) (v n : ℕ) (x : LatticeSite d) (T : ℝ≥0) :
    (∫ z, Real.log (partitionFunction hd β
      (fun j => clampDisorder T (X (shiftIndex v x j) z)) n) ∂P) =
      ∫ z, Real.log (partitionFunction hd β (fun j => clampDisorder T (X j z)) n) ∂P := by
  have hm : Measurable (fun η : (ℕ+ × LatticeSite d) → ℝ =>
      Real.log (partitionFunction hd β (fun j => clampDisorder T (η j)) n)) :=
    (measurable_partitionFunction hd β
      (fun j => (measurable_clampDisorder T).comp (measurable_pi_apply j)) n).log
  exact ((identDistrib_shifted_disorder_field ν P X hi hl v x).comp hm).integral_eq

theorem integrable_shifted_log_partition {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) (β : ℝ≥0) (P : Measure Ω)
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hX : ∀ j, Integrable (X j) P)
    (v n : ℕ) (x : LatticeSite d) :
    Integrable (fun z => Real.log
      (partitionFunction hd β (fun j => X (shiftIndex v x j) z) n)) P :=
  integrable_log_partitionFunction_of_integrable hd β (fun j => hX (shiftIndex v x j)) n

theorem integrable_clipped_log_partition {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ j, Measurable (X j))
    (n : ℕ) (T : ℝ≥0) :
    Integrable (fun z => Real.log
      (partitionFunction hd β (fun j => clampDisorder T (X j z)) n)) P := by
  have hmL := (measurable_partitionFunction hd β
    (fun j => (measurable_clampDisorder T).comp (hm j)) n).log
  apply (integrable_const ((β : ℝ) * (n : ℝ) * (T : ℝ))).mono' hmL.aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]
    exact abs_log_partitionFunction_le_of_bounded hd β _ _ fun j => abs_clampDisorder_le T _

theorem hasSubgaussianMGF_shifted_clipped_log_partition {Ω : Type*} [MeasurableSpace Ω]
    {d n : ℕ} (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hl : ∀ j, IdentDistrib (X j) id P ν) (v : ℕ) (x : LatticeSite d) (T : ℝ≥0) :
    let L (z : Ω) := Real.log
      (partitionFunction hd β (fun j => clampDisorder T (X (shiftIndex v x j) z)) n)
    let m : ℝ := ∫ z, Real.log
      (partitionFunction hd β (fun j => clampDisorder T (X j z)) n) ∂P
    HasSubgaussianMGF (fun z => L z - m) ((n : ℝ≥0) * (2 * β * T) ^ 2) P := by
  intro L m
  have hs := hasSubgaussianMGF_clipped_log_partition (N := n) hd β ν P
    (fun j z => X (shiftIndex v x j) z) (fun j => hm (shiftIndex v x j))
    (hi.precomp (shiftIndex_injective v x)) (fun j => hl (shiftIndex v x j)) T
  have he := integral_shifted_clipped_log_partition hd β ν P X hi hl v n x T
  apply hs.congr
  exact Eventually.of_forall fun z => congrArg (fun a : ℝ => L z - a) he

/-- The old clipping theorem's integrability premise is produced here from
the actual coordinate first moments, including for a zero-length segment. -/
theorem integral_shifted_log_partition_clipping_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a : ℝ) (ha : 0 < a) (he : Integrable (fun y : ℝ => Real.exp (a * |y|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (X j)) (hl : ∀ j, IdentDistrib (X j) id P ν)
    (v n : ℕ) (x : LatticeSite d) (T : ℝ≥0) :
    (∫ z, |Real.log (partitionFunction hd β (fun j => X (shiftIndex v x j) z) n) -
      Real.log (partitionFunction hd β
        (fun j => clampDisorder T (X (shiftIndex v x j) z)) n)| ∂P) ≤
      (β : ℝ) * (n : ℝ) * (2 * (n : ℝ) + 1) ^ d *
        ((2 / a) * ∫ y : ℝ, Real.exp (a * |y|) ∂ν) * Real.exp (-(a / 2) * (T : ℝ)) := by
  have hX : ∀ j, Integrable (X j) P := integrable_iid_coordinates ν P X hl ⟨a, ha, he⟩
  exact integral_abs_log_partition_clipping_le hd β ν a ha he P
    (fun j z => X (shiftIndex v x j) z) (fun j => hm (shiftIndex v x j))
    (fun j => hl (shiftIndex v x j)) n T
    (integrable_shifted_log_partition hd β P X hX v n x)

theorem integral_interval_log_ratio_error_eq_of_iid_law {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (Y : (ℕ+ × LatticeSite d) → Ξ → ℝ)
    (hiX : iIndepFun X P) (hiY : iIndepFun Y Q)
    (hlX : ∀ j, IdentDistrib (X j) id P ν) (hlY : ∀ j, IdentDistrib (Y j) id Q ν)
    (β : ℝ≥0) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t c : ℝ) :
    (∫ z, |Real.log (intervalPerturbedPartitionFunction hd β (fun j => X j z) a b ha hab hb t /
      partitionFunction hd β (fun j => X j z) N) / ((Finset.Icc a b).card : ℝ) - c| ∂P) =
    ∫ z, |Real.log (intervalPerturbedPartitionFunction hd β (fun j => Y j z) a b ha hab hb t /
      partitionFunction hd β (fun j => Y j z) N) / ((Finset.Icc a b).card : ℝ) - c| ∂Q :=
  ((identDistrib_iid_common_law ν P Q X Y hiX hiY hlX hlY).comp
    (measurable_interval_log_ratio_error hd β a b ha hab hb t c)).integral_eq

end
end LeanPractice.PathOverlap.Internal
