module

public import LeanPractice.PathOverlap.AuxiliaryFiniteVolumeDefinitions
public import LeanPractice.PathOverlap.Internal.AuxiliaryOneSite
public import LeanPractice.PathOverlap.Internal.FinitePartition
public import LeanPractice.PathOverlap.Internal.FiniteAffineExponentialConvexity
public import LeanPractice.PathOverlap.FreeEnergies
import LeanPractice.PathOverlap.Internal.IntervalDisorderBasics
import LeanPractice.PathOverlap.Internal.PartitionPerturbation
import LeanPractice.PathOverlap.Internal.IidFreeEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Genuine finite expectations and parameter estimates for the auxiliary polymer. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u v
namespace LeanPractice.PathOverlap.Internal
public section

theorem integrable_auxiliary_site_field {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hν : Integrable id ν)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (β : ℝ≥0) (t : ℝ) (j) :
    Integrable (fun z => (β : ℝ) * ω j z + t * boundedDisorderObservable (ω j z)) P := by
  have hX : Integrable (ω j) P := (hLaw j).integrable_iff.mpr hν
  have hm := continuous_boundedDisorderObservable.measurable.comp_aemeasurable (hLaw j).aemeasurable_fst
  have hh : Integrable (fun z => boundedDisorderObservable (ω j z)) P := by
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using abs_boundedDisorderObservable_le_one (ω j z)
  exact (hX.const_mul (β : ℝ)).add (hh.const_mul t)

theorem integrable_log_auxiliaryPartitionFunction {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hν : Integrable id ν)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ+) (β : ℝ≥0) (t : ℝ) :
    Integrable (fun z => Real.log (auxiliaryPartitionFunction hd β (fun j => ω j z) N.val t)) P :=
  integrable_log_partitionFunction_of_integrable hd 1
    (integrable_auxiliary_site_field ν P ω hν hLaw β t) N.val

theorem auxiliaryPartitionFunction_zero {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    auxiliaryPartitionFunction hd β ω N 0 = partitionFunction hd β ω N := by
  unfold auxiliaryPartitionFunction partitionFunction polymerPathWeight
  simp only [zero_mul, add_zero, NNReal.coe_one, one_mul, Finset.mul_sum]

theorem auxiliaryFiniteFreeEnergy_zero {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (N : ℕ+) (β : AdmissibleTemperature ν) :
    auxiliaryFiniteFreeEnergy hd ν P ω (integrable_disorder_id hexp) hl N
      (⟨β.val, β.property.1.le⟩ : ℝ≥0) 0 =
      originalFiniteFreeEnergy hd ν P ω hexp hi hl N β := by
  let b : ℝ≥0 := NNReal.mk β.val β.property.1.le
  change (∫ z, Real.log (auxiliaryPartitionFunction hd b (fun j => ω j z) N.val 0) ∂P) /
    (N.val : ℝ) =
    (∫ z, Real.log (partitionFunction hd b (fun j => ω j z) N.val) ∂P) / (N.val : ℝ)
  simp only [auxiliaryPartitionFunction_zero]

theorem auxiliaryFiniteFreeEnergy_eq_of_iid_law {Ω : Type u} {Ξ : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : Integrable id ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (Y : (ℕ+ × LatticeSite d) → Ξ → ℝ)
    (hiX : iIndepFun X P) (hiY : iIndepFun Y Q)
    (hlX : ∀ j, IdentDistrib (X j) id P ν) (hlY : ∀ j, IdentDistrib (Y j) id Q ν)
    (N : ℕ+) (β : ℝ≥0) (t : ℝ) :
    auxiliaryFiniteFreeEnergy hd ν P X hν hlX N β t =
      auxiliaryFiniteFreeEnergy hd ν Q Y hν hlY N β t := by
  have hm (j : ℕ+ × LatticeSite d) : Measurable
      (fun η : (ℕ+ × LatticeSite d) → ℝ =>
        (β : ℝ) * η j + t * boundedDisorderObservable (η j)) :=
    ((measurable_pi_apply j).const_mul _).add
      ((continuous_boundedDisorderObservable.measurable.comp (measurable_pi_apply j)).const_mul t)
  have hF : Measurable (fun η : (ℕ+ × LatticeSite d) → ℝ =>
      Real.log (auxiliaryPartitionFunction hd β η N.val t)) :=
    (measurable_partitionFunction hd 1 hm N.val).log
  have h := (identDistrib_iid_common_law ν P Q X Y hiX hiY hlX hlY).comp hF
  exact congrArg (fun r : ℝ => r / (N.val : ℝ)) h.integral_eq

theorem convexOn_log_auxiliaryPartitionFunction {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) :
    ConvexOn ℝ univ (fun t => Real.log (auxiliaryPartitionFunction hd β ω N t)) := by
  let : NeZero d := ⟨hd.ne'⟩
  let j (s : WalkSteps d N) (k : ↥(Finset.Icc (1 : ℕ) N)) : ℕ+ × LatticeSite d :=
    ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
      walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)
  let A (s : WalkSteps d N) := (β : ℝ) * ∑ k, ω (j s k)
  let B (s : WalkSteps d N) := ∑ k, boundedDisorderObservable (ω (j s k))
  have hZ (t : ℝ) : auxiliaryPartitionFunction hd β ω N t =
      (∑ s : WalkSteps d N, Real.exp (A s + t * B s)) / (2 * (d : ℝ)) ^ N := by
    unfold auxiliaryPartitionFunction partitionFunction polymerPathWeight
    simp only [NNReal.coe_one, one_mul, A, B, j, Finset.sum_add_distrib, Finset.mul_sum]
  have hc : 0 < (2 * (d : ℝ)) ^ N :=
    pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hd)) N
  convert (convexOn_log_sum_exp_affine A B).add_const (-Real.log ((2 * (d : ℝ)) ^ N)) using 1
  funext t
  have hs : 0 < ∑ s : WalkSteps d N, Real.exp (A s + t * B s) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [hZ, Real.log_div hs.ne' hc.ne']
  rfl

theorem convexOn_auxiliaryFiniteFreeEnergy {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hν : Integrable id ν)
    (hl : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ+) (β : ℝ≥0) :
    ConvexOn ℝ univ (auxiliaryFiniteFreeEnergy hd ν P ω hν hl N β) := by
  have hp (z : Ω) := convexOn_log_auxiliaryPartitionFunction (N := N.val) hd β (fun j => ω j z)
  have hInt (t : ℝ) := integrable_log_auxiliaryPartitionFunction hd ν P ω hν hl N β t
  have hg := integral_convexOn_of_integrand_ae convex_univ
    (Eventually.of_forall hp) (fun t _ => hInt t)
  change ConvexOn ℝ univ (fun t =>
    (∫ z, Real.log (auxiliaryPartitionFunction hd β (fun j => ω j z) N.val t) ∂P) / (N.val : ℝ))
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have h := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h
  calc
    _ ≤ (a * (∫ z, Real.log (auxiliaryPartitionFunction hd β (fun j => ω j z) N.val x) ∂P) +
        b * (∫ z, Real.log (auxiliaryPartitionFunction hd β (fun j => ω j z) N.val y) ∂P)) /
        (N.val : ℝ) := div_le_div_of_nonneg_right h (Nat.cast_nonneg N.val)
    _ = _ := by ring

theorem abs_log_auxiliaryPartitionFunction_sub_le {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (t s : ℝ) :
    |Real.log (auxiliaryPartitionFunction hd β ω N t) -
      Real.log (auxiliaryPartitionFunction hd β ω N s)| ≤ (N : ℝ) * |t - s| := by
  have h := abs_log_partitionFunction_sub_le (N := N) hd 1
    (fun j => (β : ℝ) * ω j + t * boundedDisorderObservable (ω j))
    (fun j => (β : ℝ) * ω j + s * boundedDisorderObservable (ω j)) ((N : ℝ) * |t - s|) ?_
  · simpa only [auxiliaryPartitionFunction, NNReal.coe_one, one_mul] using h
  · intro p
    let j (k : ↥(Finset.Icc (1 : ℕ) N)) : ℕ+ × LatticeSite d :=
      ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
        walkPositionAt hd p k.val (Finset.mem_Icc.mp k.property).2)
    have heq : (∑ k, ((β : ℝ) * ω (j k) + t * boundedDisorderObservable (ω (j k)))) -
        (∑ k, ((β : ℝ) * ω (j k) + s * boundedDisorderObservable (ω (j k)))) =
        (t - s) * ∑ k, boundedDisorderObservable (ω (j k)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    change |(∑ k, ((β : ℝ) * ω (j k) + t * boundedDisorderObservable (ω (j k)))) -
      (∑ k, ((β : ℝ) * ω (j k) + s * boundedDisorderObservable (ω (j k))))| ≤ _
    rw [heq, abs_mul]
    have hb : |∑ k, boundedDisorderObservable (ω (j k))| ≤ (N : ℝ) := by
      calc
        _ ≤ ∑ k, |boundedDisorderObservable (ω (j k))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : ↥(Finset.Icc (1 : ℕ) N), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => abs_boundedDisorderObservable_le_one (ω (j k))
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg (t - s))).trans_eq (mul_comm _ _)

theorem abs_auxiliaryFiniteFreeEnergy_sub_le {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hν : Integrable id ν)
    (hl : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ+) (β : ℝ≥0) (t s : ℝ) :
    |auxiliaryFiniteFreeEnergy hd ν P ω hν hl N β t -
      auxiliaryFiniteFreeEnergy hd ν P ω hν hl N β s| ≤ |t - s| := by
  let L (t : ℝ) (z : Ω) := Real.log (auxiliaryPartitionFunction hd β (fun j => ω j z) N.val t)
  have hi (t : ℝ) : Integrable (L t) P :=
    integrable_log_auxiliaryPartitionFunction hd ν P ω hν hl N β t
  have hdiff : |(∫ z, L t z ∂P) - ∫ z, L s z ∂P| ≤ (N.val : ℝ) * |t - s| := by
    rw [← integral_sub (hi t) (hi s)]
    calc
      _ ≤ ∫ z, |L t z - L s z| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _z : Ω, (N.val : ℝ) * |t - s| ∂P :=
        integral_mono ((hi t).sub (hi s)).abs (integrable_const _)
          (fun z => abs_log_auxiliaryPartitionFunction_sub_le hd β (fun j => ω j z) t s)
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  change |(∫ z, L t z ∂P) / (N.val : ℝ) - (∫ z, L s z ∂P) / (N.val : ℝ)| ≤ _
  have hN : (0 : ℝ) < N.val := Nat.cast_pos.mpr N.property
  rw [← sub_div, abs_div, abs_of_pos hN]
  apply (div_le_iff₀ hN).2
  exact hdiff.trans_eq (mul_comm _ _)

theorem lipschitzWith_auxiliaryFiniteFreeEnergy {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hν : Integrable id ν)
    (hl : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ+) (β : ℝ≥0) :
    LipschitzWith 1 (auxiliaryFiniteFreeEnergy hd ν P ω hν hl N β) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    abs_auxiliaryFiniteFreeEnergy_sub_le hd ν P ω hν hl N β t s

end
end LeanPractice.PathOverlap.Internal
