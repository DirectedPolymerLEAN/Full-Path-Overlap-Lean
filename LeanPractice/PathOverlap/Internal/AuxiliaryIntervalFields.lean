module

public import LeanPractice.PathOverlap.Frozen.Revised.AuxiliaryIntervalPartitionFunction
public import LeanPractice.PathOverlap.Internal.AuxiliaryFiniteVolumeAnalysis
public import LeanPractice.PathOverlap.Internal.IntervalPartitionBounds
import LeanPractice.PathOverlap.Internal.IidFreeEnergy
import Mathlib.Tactic.Ring

/-! The actual bounded interval perturbation as a site field, with genuine
finite expectations and iid-law invariance. Manuscript times remain 1 through N. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
@[expose] public section

noncomputable def auxiliaryIntervalField {d : ℕ} (β : ℝ≥0) (t : ℝ) (a b : ℕ)
    (ω : ℕ+ × LatticeSite d → ℝ) (j : ℕ+ × LatticeSite d) : ℝ :=
  (β : ℝ) * ω j + (if a ≤ j.1.val ∧ j.1.val ≤ b then t else 0) *
    boundedDisorderObservable (ω j)

theorem sum_auxiliaryIntervalField {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (t : ℝ) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (ω : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) :
    (∑ k : ↥(Finset.Icc (1 : ℕ) N), auxiliaryIntervalField β t a b ω
      ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
        walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)) =
      (β : ℝ) * ∑ k : ↥(Finset.Icc (1 : ℕ) N), ω
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2) +
      t * ∑ k : ↥(Finset.Icc a b), boundedDisorderObservable (ω
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (ha.trans (Finset.mem_Icc.mp k.property).1)⟩ : ℕ+),
          walkPositionAt hd s k.val ((Finset.mem_Icc.mp k.property).2.trans hb))) := by
  have h := sum_intervalCoefficientField hd 0 t a b ha hab hb
    (fun j => boundedDisorderObservable (ω j)) s
  simp only [intervalCoefficientField, NNReal.coe_zero, zero_add, zero_mul] at h
  simp only [auxiliaryIntervalField, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h]

theorem auxiliaryIntervalPartitionFunction_eq_field {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t : ℝ) :
    auxiliaryIntervalPartitionFunction hd β ω a b ha hab hb t =
      partitionFunction hd 1 (auxiliaryIntervalField β t a b ω) N := by
  unfold auxiliaryIntervalPartitionFunction partitionFunction polymerPathWeight
  apply congrArg (fun v : ℝ => v / (2 * (d : ℝ)) ^ N)
  apply Finset.sum_congr rfl
  intro s _
  simp only [NNReal.coe_one, one_mul]
  exact congrArg Real.exp (sum_auxiliaryIntervalField hd β t a b ha hab hb ω s).symm

theorem auxiliaryIntervalPartitionFunction_pos {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t : ℝ) :
    0 < auxiliaryIntervalPartitionFunction hd β ω a b ha hab hb t := by
  rw [auxiliaryIntervalPartitionFunction_eq_field]
  exact partitionFunction_pos hd 1 _ N

theorem auxiliaryIntervalPartitionFunction_zero {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    auxiliaryIntervalPartitionFunction hd β ω a b ha hab hb 0 = partitionFunction hd β ω N := by
  simp only [auxiliaryIntervalPartitionFunction, zero_mul, add_zero,
    partitionFunction, polymerPathWeight]

theorem measurable_auxiliaryIntervalPartitionFunction {d N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (hd : 0 < d) (β : ℝ≥0)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ j, Measurable (ω j))
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t : ℝ) :
    Measurable (fun z => auxiliaryIntervalPartitionFunction hd β (fun j => ω j z) a b ha hab hb t) := by
  have hfield (j : ℕ+ × LatticeSite d) : Measurable
      (fun z => auxiliaryIntervalField β t a b (fun k => ω k z) j) :=
    ((hm j).const_mul (β : ℝ)).add
      ((continuous_boundedDisorderObservable.measurable.comp (hm j)).const_mul _)
  simpa only [auxiliaryIntervalPartitionFunction_eq_field] using
    measurable_partitionFunction hd 1 hfield N

theorem integrable_log_auxiliaryIntervalPartitionFunction {d N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hν : Integrable id ν)
    (hl : ∀ j, IdentDistrib (ω j) id P ν) (β : ℝ≥0)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t : ℝ) :
    Integrable (fun z => Real.log
      (auxiliaryIntervalPartitionFunction hd β (fun j => ω j z) a b ha hab hb t)) P := by
  have hfield (j : ℕ+ × LatticeSite d) : Integrable
      (fun z => auxiliaryIntervalField β t a b (fun k => ω k z) j) P :=
    integrable_auxiliary_site_field ν P ω hν hl β
      (if a ≤ j.1.val ∧ j.1.val ≤ b then t else 0) j
  simpa only [auxiliaryIntervalPartitionFunction_eq_field] using
    integrable_log_partitionFunction_of_integrable hd 1 hfield N

theorem integrable_auxiliary_interval_log_ratio_error {d N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hν : Integrable id ν)
    (hl : ∀ j, IdentDistrib (ω j) id P ν) (β : ℝ≥0)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t c : ℝ) :
    Integrable (fun z => |Real.log
      (auxiliaryIntervalPartitionFunction hd β (fun j => ω j z) a b ha hab hb t /
        partitionFunction hd β (fun j => ω j z) N) /
      ((Finset.Icc a b).card : ℝ) - c|) P := by
  have ht := integrable_log_auxiliaryIntervalPartitionFunction hd ν P ω hν hl β a b ha hab hb t
  have h0 := integrable_log_partitionFunction_of_integrable hd β
    (fun j => (hl j).integrable_iff.2 hν) N
  have hr : Integrable (fun z => Real.log
      (auxiliaryIntervalPartitionFunction hd β (fun j => ω j z) a b ha hab hb t /
        partitionFunction hd β (fun j => ω j z) N)) P := by
    refine (ht.sub h0).congr (Eventually.of_forall fun z => ?_)
    exact (Real.log_div
      (auxiliaryIntervalPartitionFunction_pos hd β (fun j => ω j z) a b ha hab hb t).ne'
      (partitionFunction_pos hd β (fun j => ω j z) N).ne').symm
  exact ((hr.div_const _).sub (integrable_const c)).abs

theorem measurable_auxiliary_interval_log_ratio_error {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t c : ℝ) :
    Measurable (fun ω : (ℕ+ × LatticeSite d) → ℝ => |Real.log
      (auxiliaryIntervalPartitionFunction hd β ω a b ha hab hb t / partitionFunction hd β ω N) /
      ((Finset.Icc a b).card : ℝ) - c|) := by
  have hnum : Measurable (fun ω : (ℕ+ × LatticeSite d) → ℝ =>
      auxiliaryIntervalPartitionFunction hd β ω a b ha hab hb t) :=
    measurable_auxiliaryIntervalPartitionFunction hd β
      (fun j (ω : (ℕ+ × LatticeSite d) → ℝ) => ω j)
      (fun j => measurable_pi_apply j) a b ha hab hb t
  have hden : Measurable (fun ω : (ℕ+ × LatticeSite d) → ℝ => partitionFunction hd β ω N) :=
    measurable_partitionFunction hd β (fun j => measurable_pi_apply j) N
  have hval : Measurable (fun ω : (ℕ+ × LatticeSite d) → ℝ =>
      Real.log (auxiliaryIntervalPartitionFunction hd β ω a b ha hab hb t /
        partitionFunction hd β ω N) / ((Finset.Icc a b).card : ℝ) - c) :=
    (((hnum.div hden).log).div_const ((Finset.Icc a b).card : ℝ)).sub_const c
  simpa only [Real.norm_eq_abs] using hval.norm

theorem integral_auxiliary_interval_log_ratio_error_eq_of_iid_law {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (Y : (ℕ+ × LatticeSite d) → Ξ → ℝ)
    (hiX : iIndepFun X P) (hiY : iIndepFun Y Q)
    (hlX : ∀ j, IdentDistrib (X j) id P ν) (hlY : ∀ j, IdentDistrib (Y j) id Q ν)
    (β : ℝ≥0) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t c : ℝ) :
    (∫ z, |Real.log
      (auxiliaryIntervalPartitionFunction hd β (fun j => X j z) a b ha hab hb t /
        partitionFunction hd β (fun j => X j z) N) / ((Finset.Icc a b).card : ℝ) - c| ∂P) =
    ∫ z, |Real.log
      (auxiliaryIntervalPartitionFunction hd β (fun j => Y j z) a b ha hab hb t /
        partitionFunction hd β (fun j => Y j z) N) / ((Finset.Icc a b).card : ℝ) - c| ∂Q := by
  exact ((identDistrib_iid_common_law ν P Q X Y hiX hiY hlX hlY).comp
    (measurable_auxiliary_interval_log_ratio_error hd β a b ha hab hb t c)).integral_eq

end
end LeanPractice.PathOverlap.Internal
