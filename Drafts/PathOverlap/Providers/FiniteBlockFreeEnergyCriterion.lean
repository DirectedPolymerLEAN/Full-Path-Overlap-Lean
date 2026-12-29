module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import LeanPractice.PathOverlap.RevisedDefinitions
public import LeanPractice.PathOverlap.NormalizedDisorder
public import LeanPractice.PathOverlap.WalkCollisionDefinitions
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction
public import LeanPractice.PathOverlap.Internal.FiniteDisorderBox
public import LeanPractice.PathOverlap.Internal.FinitePartitionMaxima
public import LeanPractice.PathOverlap.Internal.PathConcatenation
import LeanPractice.PathOverlap.Internal.PhaseAbsorption
import LeanPractice.PathOverlap.Internal.IidEnvironment
import Mathlib.MeasureTheory.Integral.Prod
import LeanPractice.PathOverlap.Internal.IIDMeasurableVersions
import LeanPractice.PathOverlap.Internal.IntervalDisorderBasics
import Drafts.PathOverlap.Frozen.LogPartitionFunctionIntegrability

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic


open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

/-! Square-root moments and logarithmic expectations used in the block argument. -/
namespace FiniteBlock

theorem integrable_sqrt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ)
    (hf : Integrable f P) (hpos : ∀ z, 0 ≤ f z) :
    Integrable (fun z => Real.sqrt (f z)) P := by
  apply (hf.add (integrable_const (1 : ℝ))).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (Real.sqrt_le_iff).2
    constructor
    · exact add_nonneg (hpos z) zero_le_one
    · change f z ≤ (f z + 1) ^ 2
      nlinarith only [hpos z, sq_nonneg (f z)]

theorem integral_log_le_twice_log_integral_sqrt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ)
    (hf : Integrable f P) (hpos : ∀ z, 0 < f z)
    (hlog : Integrable (fun z => Real.log (f z)) P) :
    (∫ z, Real.log (f z) ∂P) ≤ 2 * Real.log (∫ z, Real.sqrt (f z) ∂P) := by
  have hsqrt := integrable_sqrt P f hf (fun z => (hpos z).le)
  have heq : (fun z => Real.log (Real.sqrt (f z))) = fun z => Real.log (f z) / 2 :=
    funext fun z => Real.log_sqrt (hpos z).le
  have hi : Integrable (fun z => Real.log (Real.sqrt (f z))) P := by
    rw [heq]
    exact hlog.div_const 2
  have hexp : (fun z => Real.exp (Real.log (Real.sqrt (f z)))) = fun z => Real.sqrt (f z) :=
    funext fun z => Real.exp_log (Real.sqrt_pos.2 (hpos z))
  have hei : Integrable (fun z => Real.exp (Real.log (Real.sqrt (f z)))) P := by
    rw [hexp]
    exact hsqrt
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hi hei
  rw [hexp] at hj
  have hl := Real.log_le_log (Real.exp_pos _) hj
  rw [Real.log_exp, heq, integral_div] at hl
  linarith only [hl]


theorem sqrt_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Real.sqrt_zero, le_refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sqrt_add_le_sum _ _ (hf a (Finset.mem_insert_self _ _))
      (Finset.sum_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))).trans
      (add_le_add le_rfl (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

theorem weighted_endpoint_sum {d M : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (f : LatticeSite d → ℝ) :
    (∑ x ∈ latticeBox d M, pointToPointPartitionFunction hd β ω M x * f x) =
      (∑ s : WalkSteps d M, polymerPathWeight hd β ω s *
        f (walkPositionAt hd s M le_rfl)) / (2 * (d : ℝ)) ^ M := by
  classical
  unfold pointToPointPartitionFunction
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_eq_single (walkPositionAt hd s M le_rfl)]
  · rw [ite_eq_left rfl]
  · intro x _ hne
    exact ite_eq_right (Ne.symm hne)
  · intro hnot
    exact False.elim (hnot (walkPositionAt_mem_latticeBox hd s M le_rfl))

theorem normalized_partition_append {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (M N : ℕ) :
    normalizedPartitionFunction hd ν β hExp ω (M + N) =
      ∑ x ∈ latticeBox d M,
        normalizedPointToPointPartitionFunction hd ν β hExp ω M x *
          normalizedPartitionFunction hd ν β hExp (ω ∘ shiftIndex M x) N := by
  have hsum : (∑ x ∈ latticeBox d M,
      pointToPointPartitionFunction hd β ω M x *
        partitionFunction hd β (ω ∘ shiftIndex M x) N) =
      partitionFunction hd β ω (M + N) :=
    (weighted_endpoint_sum hd β ω _).trans (partitionFunction_append hd β ω).symm
  have hnorm : Real.exp (-((M + N : ℕ) : ℝ) * cgf id ν (β : ℝ)) =
      Real.exp (-(M : ℝ) * cgf id ν (β : ℝ)) *
        Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  change Real.exp (-((M + N : ℕ) : ℝ) * cgf id ν (β : ℝ)) *
    partitionFunction hd β ω (M + N) = _
  rw [hnorm, ← hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold normalizedPointToPointPartitionFunction normalizedPartitionFunction
  ring

theorem sqrt_normalized_partition_append_le {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (M N : ℕ) :
    Real.sqrt (normalizedPartitionFunction hd ν β hExp ω (M + N)) ≤
      ∑ x ∈ latticeBox d M,
        Real.sqrt (normalizedPointToPointPartitionFunction hd ν β hExp ω M x) *
          Real.sqrt (normalizedPartitionFunction hd ν β hExp (ω ∘ shiftIndex M x) N) := by
  rw [normalized_partition_append hd ν β hExp ω M N]
  apply (sqrt_sum_le _ _ (fun x _ => mul_nonneg
    (normalizedPointToPointPartitionFunction_nonneg hd ν β hExp ω M x)
    (normalizedPartitionFunction_pos hd ν β hExp (ω ∘ shiftIndex M x) N).le)).trans_eq
  apply Finset.sum_congr rfl
  intro x _
  exact Real.sqrt_mul (normalizedPointToPointPartitionFunction_nonneg hd ν β hExp ω M x) _



theorem measurable_normalized_partition {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ j, Measurable (ω j)) (N : ℕ) :
    Measurable (fun z => normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N) :=
  (measurable_partitionFunction hd β hm N).const_mul _

theorem normalized_endpoint_congr_before {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    {η ζ : ℕ+ × LatticeSite d → ℝ}
    (h : ∀ j, j.1.val ≤ N → η j = ζ j) (x : LatticeSite d) :
    normalizedPointToPointPartitionFunction hd ν β hExp η N x =
      normalizedPointToPointPartitionFunction hd ν β hExp ζ N x := by
  unfold normalizedPointToPointPartitionFunction pointToPointPartitionFunction
  congr 2
  apply Finset.sum_congr rfl
  intro s _
  split_ifs
  · exact polymerPathWeight_congr_before hd β h s
  · rfl

theorem sqrt_endpoint_integrable {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ) (x : LatticeSite d) :
    Integrable (fun z => Real.sqrt
      (normalizedPointToPointPartitionFunction hd ν β hExp (fun j => ω j z) N x)) P :=
  integrable_sqrt P _ (integrable_normalizedPointToPointPartitionFunction hd ν β hExp P ω hi hLaw N x)
    (fun z => normalizedPointToPointPartitionFunction_nonneg hd ν β hExp (fun j => ω j z) N x)

theorem sqrt_partition_integrable {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ) :
    Integrable (fun z => Real.sqrt
      (normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N)) P :=
  integrable_sqrt P _ (integrable_normalizedPartitionFunction hd ν β hExp P ω hi hLaw N)
    (fun z => (normalizedPartitionFunction_pos hd ν β hExp (fun j => ω j z) N).le)

theorem sum_integral_sqrt_endpoints_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ) :
    (∑ x ∈ latticeBox d N, ∫ z, Real.sqrt
      (normalizedPointToPointPartitionFunction hd ν β hExp (fun j => ω j z) N x) ∂P) ≤
      (2 * (N : ℝ) + 1) ^ d *
        (∫ z, Real.sqrt (normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N) ∂P) := by
  calc
    _ ≤ ∑ _x ∈ latticeBox d N, ∫ z, Real.sqrt
        (normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N) ∂P := by
      apply Finset.sum_le_sum
      intro x _
      exact integral_mono (sqrt_endpoint_integrable hd ν β hExp P ω hi hLaw N x)
        (sqrt_partition_integrable hd ν β hExp P ω hi hLaw N)
        (fun z => Real.sqrt_le_sqrt
          (normalizedPointToPointPartitionFunction_le_plane hd ν β hExp (fun j => ω j z) N x))
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, card_latticeBox]
      push_cast
      rfl



theorem integral_sqrt_partition_append_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j))
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (M N : ℕ) :
    (∫ z, Real.sqrt (normalizedPartitionFunction hd ν β hExp (fun j => ω j z) (M + N)) ∂P) ≤
      (∑ x ∈ latticeBox d M, ∫ z, Real.sqrt
        (normalizedPointToPointPartitionFunction hd ν β hExp (fun j => ω j z) M x) ∂P) *
      (∫ z, Real.sqrt (normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N) ∂P) := by
  let S : Set (ℕ+ × LatticeSite d) := {j | M < j.1.val}
  let A (K : ℕ) (z : Ω) := Real.sqrt
    (normalizedPartitionFunction hd ν β hExp (fun j => ω j z) K)
  let Q (x : LatticeSite d) (z : Ω) := Real.sqrt
    (normalizedPointToPointPartitionFunction hd ν β hExp (fun j => ω j z) M x)
  let R (x : LatticeSite d) (z : Ω) := Real.sqrt
    (normalizedPartitionFunction hd ν β hExp (fun j => ω (shiftIndex M x j) z) N)
  have hF (K : ℕ) : Measurable (fun η : (ℕ+ × LatticeSite d) → ℝ =>
      Real.sqrt (normalizedPartitionFunction hd ν β hExp η K)) :=
    (measurable_normalized_partition (Ω := (ℕ+ × LatticeSite d) → ℝ) hd ν β hExp (fun j η => η j)
      (fun j => measurable_pi_apply j) K).sqrt
  have hRdist (x : LatticeSite d) : IdentDistrib (R x) (A N) P P :=
    (identDistrib_reindex hm hi hLaw (shiftIndex_injective M x)).comp (hF N)
  have hQi (x : LatticeSite d) : Integrable (Q x) P :=
    sqrt_endpoint_integrable hd ν β hExp P ω hi hLaw M x
  have hRi (x : LatticeSite d) : Integrable (R x) P :=
    (hRdist x).integrable_iff.2 (sqrt_partition_integrable hd ν β hExp P ω hi hLaw N)
  let V (w : Ω × Ω) := ∑ x ∈ latticeBox d M, Q x w.1 * R x w.2
  have hTi (x : LatticeSite d) :
      Integrable (fun w : Ω × Ω => Q x w.1 * R x w.2) (P.prod P) :=
    (hQi x).mul_prod (hRi x)
  have hVi : Integrable V (P.prod P) :=
    integrable_finsetSum _ (fun x _ => hTi x)
  let Z (w : Ω × Ω) := Real.sqrt
    (normalizedPartitionFunction hd ν β hExp (fun j => refresh S ω j w) (M + N))
  have hZdist : IdentDistrib (A (M + N)) Z P (P.prod P) :=
    (identDistrib_refresh S hm hi).comp (hF (M + N))
  have hZi : Integrable Z (P.prod P) :=
    hZdist.integrable_iff.1 (sqrt_partition_integrable hd ν β hExp P ω hi hLaw (M + N))
  have hpoint (w : Ω × Ω) : Z w ≤ V w := by
    have hbefore (j : ℕ+ × LatticeSite d) (hj : j.1.val ≤ M) :
        refresh S ω j w = ω j w.1 := by
      have hj' : j ∉ S := Nat.not_lt_of_ge hj
      exact ite_eq_right hj'
    have hafter (x : LatticeSite d) :
        ((fun j => refresh S ω j w) ∘ shiftIndex M x) =
          (fun j => ω (shiftIndex M x j) w.2) := by
      funext j
      have hj : shiftIndex M x j ∈ S := Nat.lt_add_of_pos_right j.1.property
      exact ite_eq_left hj
    have h := sqrt_normalized_partition_append_le hd ν β hExp
      (fun j => refresh S ω j w) M N
    have heq : (∑ x ∈ latticeBox d M,
        Real.sqrt (normalizedPointToPointPartitionFunction hd ν β hExp
          (fun j => refresh S ω j w) M x) *
        Real.sqrt (normalizedPartitionFunction hd ν β hExp
          ((fun j => refresh S ω j w) ∘ shiftIndex M x) N)) = V w := by
      apply Finset.sum_congr rfl
      intro x _
      exact congrArg₂ (· * ·)
        (congrArg Real.sqrt (normalized_endpoint_congr_before hd ν β hExp hbefore x))
        (congrArg (fun η => Real.sqrt (normalizedPartitionFunction hd ν β hExp η N)) (hafter x))
    exact h.trans_eq heq
  have hVE : (∫ w, V w ∂P.prod P) =
      (∑ x ∈ latticeBox d M, ∫ z, Q x z ∂P) * (∫ z, A N z ∂P) := by
    rw [integral_finsetSum _ (fun x _ => hTi x)]
    simp_rw [integral_prod_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    exact congrArg (fun a : ℝ => (∫ z, Q x z ∂P) * a) (hRdist x).integral_eq
  calc
    _ = ∫ w, Z w ∂P.prod P := hZdist.integral_eq
    _ ≤ ∫ w, V w ∂P.prod P := integral_mono hZi hVi hpoint
    _ = _ := hVE



/-- Repeating a block with the approved small square-root moment gives geometric decay. -/
theorem sqrt_moment_blocks_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j))
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ)
    (hsmall : (∫ z, Real.sqrt
      (normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N) ∂P) ≤
      1 / (Real.sqrt 2 * (2 * (N : ℝ) + 1) ^ d)) (k : ℕ) :
    (∫ z, Real.sqrt
      (normalizedPartitionFunction hd ν β hExp (fun j => ω j z) (k * N)) ∂P) ≤
      (1 / Real.sqrt 2) ^ k := by
  have hroot : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hcube : 0 < (2 * (N : ℝ) + 1) ^ d := pow_pos (by positivity) _
  have hcoeff : (∑ x ∈ latticeBox d N, ∫ z, Real.sqrt
      (normalizedPointToPointPartitionFunction hd ν β hExp (fun j => ω j z) N x) ∂P) ≤
      1 / Real.sqrt 2 := by
    refine (sum_integral_sqrt_endpoints_le hd ν β hExp P ω hi hLaw N).trans ?_
    refine (mul_le_mul_of_nonneg_left hsmall hcube.le).trans_eq ?_
    field_simp
  induction k with
  | zero =>
    simp only [zero_mul, pow_zero]
    have hz (z : Ω) : normalizedPartitionFunction hd ν β hExp (fun j => ω j z) 0 = 1 := by
      unfold normalizedPartitionFunction
      rw [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, one_mul, partitionFunction_zero]
    simp only [hz, Real.sqrt_one, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, le_refl]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    refine (integral_sqrt_partition_append_le hd ν β hExp P ω hm hi hLaw N (k * N)).trans ?_
    calc
      _ ≤ (1 / Real.sqrt 2) * (∫ z, Real.sqrt
          (normalizedPartitionFunction hd ν β hExp (fun j => ω j z) (k * N)) ∂P) :=
        mul_le_mul_of_nonneg_right hcoeff (integral_nonneg (fun _ => Real.sqrt_nonneg _))
      _ ≤ (1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ k :=
        mul_le_mul_of_nonneg_left ih (one_div_nonneg.2 hroot.le)
      _ = (1 / Real.sqrt 2) ^ (k + 1) := (pow_succ' _ k).symm


theorem log_normalized_partition_eq {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (η : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    Real.log (normalizedPartitionFunction hd ν β hExp η N) =
      Real.log (partitionFunction hd β η N) - (N : ℝ) * cgf id ν (β : ℝ) := by
  unfold normalizedPartitionFunction
  rw [Real.log_mul (Real.exp_pos _).ne' (partitionFunction_pos hd β η N).ne', Real.log_exp]
  ring

theorem integrable_log_normalized_partition {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun y : ℝ => Real.exp (a * |y|)) ν)
    (β : AdmissibleTemperature ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ+) :
    Integrable (fun z => Real.log (normalizedPartitionFunction hd ν
      ⟨β.val, β.property.1.le⟩ β.property.2 (fun j => ω j z) N.val)) P := by
  have hlog := LeanPractice.PathOverlap.log_partition_function_integrable
    ν hexp d hd Ω P ω hi hLaw N β
  exact (hlog.sub (integrable_const ((N : ℝ) * cgf id ν β.val))).congr
    (Eventually.of_forall fun z => (log_normalized_partition_eq hd ν _ _ (fun j => ω j z) N.val).symm)

theorem normalized_finite_free_energy_eq {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun y : ℝ => Real.exp (a * |y|)) ν)
    (β : AdmissibleTemperature ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ+) :
    normalizedFiniteFreeEnergy hd ν P ω hexp hi hLaw N β =
      (∫ z, Real.log (normalizedPartitionFunction hd ν
        ⟨β.val, β.property.1.le⟩ β.property.2 (fun j => ω j z) N.val) ∂P) / (N : ℝ) := by
  let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  have heq (z : Ω) := log_normalized_partition_eq hd ν β₀ β.property.2 (fun j => ω j z) N.val
  rw [integral_congr_ae (Eventually.of_forall heq)]
  rw [integral_sub (LeanPractice.PathOverlap.log_partition_function_integrable
    ν hexp d hd Ω P ω hi hLaw N β) (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  unfold normalizedFiniteFreeEnergy originalFiniteFreeEnergy
  have hN : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 N.property).ne'
  field_simp
  rfl


theorem log_moment_blocks_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun y : ℝ => Real.exp (a * |y|)) ν)
    (β : AdmissibleTemperature ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j))
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N k : ℕ+)
    (hsmall : (∫ z, Real.sqrt (normalizedPartitionFunction hd ν
      ⟨β.val, β.property.1.le⟩ β.property.2 (fun j => ω j z) N.val) ∂P) ≤
      1 / (Real.sqrt 2 * (2 * (N : ℝ) + 1) ^ d)) :
    (∫ z, Real.log (normalizedPartitionFunction hd ν
      ⟨β.val, β.property.1.le⟩ β.property.2 (fun j => ω j z) (k * N).val) ∂P) ≤
      -(k : ℝ) * Real.log 2 := by
  let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  let f (z : Ω) := normalizedPartitionFunction hd ν β₀ β.property.2
    (fun j => ω j z) (k * N).val
  have hpos (z : Ω) : 0 < f z := normalizedPartitionFunction_pos hd ν β₀ β.property.2 _ _
  have hfi : Integrable f P := integrable_normalizedPartitionFunction hd ν β₀ β.property.2 P ω hi hLaw _
  have hsi := sqrt_partition_integrable hd ν β₀ β.property.2 P ω hi hLaw (k * N).val
  have hspos : 0 < ∫ z, Real.sqrt (f z) ∂P := by
    apply (integral_pos_iff_support_of_nonneg (fun z => Real.sqrt_nonneg (f z)) hsi).2
    have heq : Function.support (fun z => Real.sqrt (f z)) = Set.univ := by
      ext z
      simp only [Function.mem_support, ne_eq, (Real.sqrt_pos.2 (hpos z)).ne', not_false_eq_true, Set.mem_univ]
    rw [heq, measure_univ]
    exact zero_lt_one
  have hdecay : (∫ z, Real.sqrt (f z) ∂P) ≤ (1 / Real.sqrt 2) ^ k.val :=
    sqrt_moment_blocks_le hd ν β₀ β.property.2 P ω hm hi hLaw N.val hsmall k.val
  have hj := integral_log_le_twice_log_integral_sqrt P f hfi hpos
    (integrable_log_normalized_partition hd ν hexp β P ω hi hLaw (k * N))
  have hl := Real.log_le_log hspos hdecay
  calc
    _ ≤ 2 * Real.log (∫ z, Real.sqrt (f z) ∂P) := hj
    _ ≤ 2 * Real.log ((1 / Real.sqrt 2) ^ k.val) := mul_le_mul_of_nonneg_left hl (by norm_num)
    _ = -(k : ℝ) * Real.log 2 := by
      rw [Real.log_pow, one_div, Real.log_inv, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring

theorem normalized_finite_free_energy_blocks_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun y : ℝ => Real.exp (a * |y|)) ν)
    (β : AdmissibleTemperature ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j))
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N k : ℕ+)
    (hsmall : (∫ z, Real.sqrt (normalizedPartitionFunction hd ν
      ⟨β.val, β.property.1.le⟩ β.property.2 (fun j => ω j z) N.val) ∂P) ≤
      1 / (Real.sqrt 2 * (2 * (N : ℝ) + 1) ^ d)) :
    normalizedFiniteFreeEnergy hd ν P ω hexp hi hLaw (k * N) β ≤ -Real.log 2 / (N : ℝ) := by
  rw [normalized_finite_free_energy_eq hd ν hexp β P ω hi hLaw (k * N)]
  apply (div_le_iff₀ (Nat.cast_pos.2 (k * N).property)).2
  have hlog := log_moment_blocks_le hd ν hexp β P ω hm hi hLaw N k hsmall
  refine hlog.trans_eq ?_
  have hN : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 N.property).ne'
  simp only [PNat.mul_coe, Nat.cast_mul]
  field_simp

/-- The actual expectation limit is bounded along repeated positive blocks. -/
theorem normalized_free_energy_le_of_small_sqrt_moment_measurable {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun y : ℝ => Real.exp (a * |y|)) ν)
    (β : AdmissibleTemperature ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j))
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ+)
    (hsmall : (∫ z, Real.sqrt (normalizedPartitionFunction hd ν
      ⟨β.val, β.property.1.le⟩ β.property.2 (fun j => ω j z) N.val) ∂P) ≤
      1 / (Real.sqrt 2 * (2 * (N : ℝ) + 1) ^ d)) :
    normalizedFreeEnergy hd ν hmean hsecond hexp β ≤ -Real.log 2 / (N : ℝ) := by
  have ht : Tendsto (fun k : ℕ+ => k * N) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with k hk
    apply hk.trans
    change k.val ≤ (k * N).val
    exact Nat.le_mul_of_pos_right k.val N.property
  exact le_of_tendsto ((normalizedFreeEnergy_spec hd ν hmean hsecond hexp Ω P ω hi hLaw β).1.comp ht)
    (Eventually.of_forall fun k =>
      normalized_finite_free_energy_blocks_le hd ν hexp β P ω hm hi hLaw N k hsmall)

end FiniteBlock

theorem normalized_free_energy_le_of_small_sqrt_moment : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (β : AdmissibleTemperature ν)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P)
  (_hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ+),
  let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  (∫ z, Real.sqrt (normalizedPartitionFunction hd ν β₀ β.property.2
    (fun j => ω j z) (N : ℕ)) ∂P) ≤
      1 / (Real.sqrt 2 * (2 * (N : ℝ) + 1) ^ d) →
  normalizedFreeEnergy hd ν hmean hsecond hexp β ≤ -Real.log 2 / (N : ℝ)
) :=
by
  intro ν _ hmean hsecond hexp d hd β Ω _ P _ ω hi hLaw N β₀ hsmall
  obtain ⟨X, hmX, hiX, hLawX, hae⟩ := exists_measurable_iid_versions P ν ω hi hLaw
  have heq : (∫ z, Real.sqrt (normalizedPartitionFunction hd ν β₀ β.property.2
      (fun j => ω j z) N.val) ∂P) =
      (∫ z, Real.sqrt (normalizedPartitionFunction hd ν β₀ β.property.2
      (fun j => X j z) N.val) ∂P) :=
    integral_congr_ae (hae.mono fun z hz => congrArg
      (fun η => Real.sqrt (normalizedPartitionFunction hd ν β₀ β.property.2 η N.val)) hz)
  rw [heq] at hsmall
  exact FiniteBlock.normalized_free_energy_le_of_small_sqrt_moment_measurable
    hd ν hmean hsecond hexp β P X hmX hiX hLawX N hsmall



end
end LeanPractice.PathOverlap.Internal
