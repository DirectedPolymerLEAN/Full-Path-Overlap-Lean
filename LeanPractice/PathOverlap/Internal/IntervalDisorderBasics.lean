module

public import LeanPractice.PathOverlap.IntervalDisorder
public import LeanPractice.PathOverlap.Internal.FinitePartition
public import LeanPractice.PathOverlap.Internal.FiniteExponentialBounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Positive finite interval partitions, measurable path observables, genuine
finite expectations, and finite nonempty families of macroscopic intervals. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem intervalPerturbedPartitionFunction_zero {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    intervalPerturbedPartitionFunction hd β ω a b ha hab hb 0 =
      partitionFunction hd β ω N := by
  simp only [intervalPerturbedPartitionFunction, zero_mul, add_zero,
    partitionFunction, polymerPathWeight]

theorem interval_card_pos {N a b : ℕ}
    (_ha : 1 ≤ a) (hab : a ≤ b) (_hb : b ≤ N) :
    0 < ((Finset.Icc a b).card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩

theorem intervalPerturbedPartitionFunction_pos {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t : ℝ) :
    0 < intervalPerturbedPartitionFunction hd β ω a b ha hab hb t := by
  let : NeZero d := ⟨hd.ne'⟩
  unfold intervalPerturbedPartitionFunction
  apply div_pos
  · exact Finset.sum_pos (fun s _ => Real.exp_pos _) Finset.univ_nonempty
  · exact pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hd)) N

theorem finite_interval_value_family (N : ℕ) (η₀ : ℝ)
    (g : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ N → ℝ) :
    {q : ℝ | ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N),
      η₀ * (N : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧ q = g a b ha hab hb}.Finite := by
  let J := {ab : ℕ × ℕ // 1 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ N ∧
    η₀ * (N : ℝ) ≤ ((Finset.Icc ab.1 ab.2).card : ℝ)}
  let j : J → Fin (N + 1) × Fin (N + 1) := fun ab =>
    (⟨ab.val.1, Nat.lt_succ_of_le (ab.property.2.1.trans ab.property.2.2.1)⟩,
      ⟨ab.val.2, Nat.lt_succ_of_le ab.property.2.2.1⟩)
  have hinj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)
  have : Finite J := Finite.of_injective j hinj
  have heq : {q : ℝ | ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N),
      η₀ * (N : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧ q = g a b ha hab hb} =
      Set.range (fun ab : J =>
        g ab.val.1 ab.val.2 ab.property.1 ab.property.2.1 ab.property.2.2.1) := by
    ext q
    constructor
    · rintro ⟨a, b, ha, hab, hb, hη, rfl⟩
      exact ⟨⟨(a, b), ha, hab, hb, hη⟩, rfl⟩
    · rintro ⟨ab, rfl⟩
      exact ⟨ab.val.1, ab.val.2, ab.property.1, ab.property.2.1,
        ab.property.2.2.1, ab.property.2.2.2, rfl⟩
  rw [heq]
  exact Set.finite_range _

theorem interval_value_family_nonempty (N : ℕ+) (η₀ : ℝ) (hη₀ : η₀ ≤ 1)
    (g : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ N.val → ℝ) :
    {q : ℝ | ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧ q = g a b ha hab hb}.Nonempty := by
  refine ⟨g 1 N.val le_rfl (Nat.succ_le_of_lt N.property) le_rfl,
    1, N.val, le_rfl, Nat.succ_le_of_lt N.property, le_rfl, ?_, rfl⟩
  simpa only [Nat.card_Icc, Nat.add_sub_cancel, one_mul] using
    mul_le_mul_of_nonneg_right hη₀ (Nat.cast_nonneg N.val : (0 : ℝ) ≤ N.val)

theorem integrable_pathIntervalDisorderAverage {d N : ℕ} {Ω : Type u}
    [MeasurableSpace Ω] (hd : 0 < d) (P : Measure Ω)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hω : ∀ j, Integrable (ω j) P)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (s : WalkSteps d N) :
    Integrable (fun z => pathIntervalDisorderAverage hd (fun j => ω j z) a b ha hab hb s) P := by
  exact (integrable_finsetSum _ (fun k _ => hω _)).div_const _

theorem integrable_polymer_interval_upper_excess {d N : ℕ} {Ω : Type u}
    [MeasurableSpace Ω] (hd : 0 < d) (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hω : ∀ j, Integrable (ω j) P)
    (β : ℝ≥0) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (r ε : ℝ) :
    Integrable (fun z => ∑ s : WalkSteps d N,
      polymerPathProbability hd β (fun j => ω j z) N s *
      max (pathIntervalDisorderAverage hd (fun j => ω j z) a b ha hab hb s - r - ε) 0) P := by
  apply integrable_finsetSum
  intro s _
  have hm := (((integrable_pathIntervalDisorderAverage hd P ω hω a b ha hab hb s).sub (integrable_const r)).sub (integrable_const ε)).sup (integrable_const 0)
  have hp := (measurable_polymerPathProbability hd β (fun j => measurable_pi_apply j) s).comp_aemeasurable
    (aemeasurable_pi_iff.2 (fun j => (hω j).aemeasurable))
  refine hm.mono' (hp.mul hm.aemeasurable).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (polymerPathProbability_pos hd β _ s).le (le_max_right _ _))]
  exact mul_le_of_le_one_left (le_max_right _ _) (polymerPathProbability_le_one hd β _ s)

theorem measurable_pathIntervalDisorderAverage {d N : ℕ} (hd : 0 < d)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (s : WalkSteps d N) :
    Measurable (fun ω : ℕ+ × LatticeSite d → ℝ =>
      pathIntervalDisorderAverage hd ω a b ha hab hb s) := by
  unfold pathIntervalDisorderAverage
  fun_prop

theorem integrable_polymer_interval_deviation_probability {d N : ℕ} {Ω : Type u}
    [MeasurableSpace Ω] (hd : 0 < d) (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hω : ∀ j, AEMeasurable (ω j) P)
    (β : ℝ≥0) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (r ε : ℝ) :
    Integrable (fun z => ∑ s : WalkSteps d N,
      if ε < |pathIntervalDisorderAverage hd (fun j => ω j z) a b ha hab hb s - r|
      then polymerPathProbability hd β (fun j => ω j z) N s else 0) P := by
  apply integrable_finsetSum
  intro s _
  have hAbs : Measurable (fun η : ℕ+ × LatticeSite d → ℝ =>
      |pathIntervalDisorderAverage hd η a b ha hab hb s - r|) := by
    simpa only [Real.norm_eq_abs] using
      ((measurable_pathIntervalDisorderAverage hd a b ha hab hb s).sub_const r).norm
  have hm : Measurable (fun η : ℕ+ × LatticeSite d → ℝ =>
      if ε < |pathIntervalDisorderAverage hd η a b ha hab hb s - r|
      then polymerPathProbability hd β η N s else 0) :=
    (measurable_polymerPathProbability hd β (fun j => measurable_pi_apply j) s).ite
      (measurableSet_lt measurable_const hAbs)
      measurable_const
  refine (integrable_const (1 : ℝ)).mono'
    (hm.comp_aemeasurable (aemeasurable_pi_iff.2 hω)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_pos (polymerPathProbability_pos hd β _ s)]
    exact polymerPathProbability_le_one hd β _ s
  · simp only [norm_zero, zero_le_one]

theorem integrable_log_intervalPerturbedPartitionFunction {d N : ℕ} {Ω : Type u}
    [MeasurableSpace Ω] (hd : 0 < d) (P : Measure Ω)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hω : ∀ j, Integrable (ω j) P)
    (β : ℝ≥0) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t : ℝ) :
    Integrable (fun z => Real.log
      (intervalPerturbedPartitionFunction hd β (fun j => ω j z) a b ha hab hb t)) P := by
  let : NeZero d := ⟨hd.ne'⟩
  let E (s : WalkSteps d N) (z : Ω) : ℝ :=
    (β : ℝ) * ∑ k : ↥(Finset.Icc (1 : ℕ) N),
        ω ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
              (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2) z
      + t * ∑ k : ↥(Finset.Icc a b),
        ω ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
              (ha.trans (Finset.mem_Icc.mp k.property).1)⟩ : ℕ+),
          walkPositionAt hd s k.val ((Finset.mem_Icc.mp k.property).2.trans hb)) z
  have hE (s : WalkSteps d N) : Integrable (E s) P := by
    exact ((integrable_finsetSum _ (fun k _ => hω _)).const_mul _).add
      ((integrable_finsetSum _ (fun k _ => hω _)).const_mul _)
  simpa only [E, card_walkSteps, intervalPerturbedPartitionFunction] using
    integrable_log_mean_exp hE

theorem integrable_interval_log_ratio_error {d N : ℕ} {Ω : Type u}
    [MeasurableSpace Ω] (hd : 0 < d) (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hω : ∀ j, Integrable (ω j) P)
    (β : ℝ≥0) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t c : ℝ) :
    Integrable (fun z => |Real.log
      (intervalPerturbedPartitionFunction hd β (fun j => ω j z) a b ha hab hb t /
        partitionFunction hd β (fun j => ω j z) N) /
      ((Finset.Icc a b).card : ℝ) - c|) P := by
  have ht := integrable_log_intervalPerturbedPartitionFunction hd P ω hω β a b ha hab hb t
  have h0 := integrable_log_intervalPerturbedPartitionFunction hd P ω hω β a b ha hab hb 0
  simp only [intervalPerturbedPartitionFunction_zero] at h0
  have hr : Integrable (fun z => Real.log
      (intervalPerturbedPartitionFunction hd β (fun j => ω j z) a b ha hab hb t /
        partitionFunction hd β (fun j => ω j z) N)) P := by
    refine (ht.sub h0).congr (Eventually.of_forall fun z => ?_)
    exact (Real.log_div
      (intervalPerturbedPartitionFunction_pos hd β (fun j => ω j z) a b ha hab hb t).ne'
      (partitionFunction_pos hd β (fun j => ω j z) N).ne').symm
  exact ((hr.div_const _).sub (integrable_const c)).abs

theorem integrable_iid_coordinates {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    ∀ j, Integrable (ω j) P := by
  intro j
  exact (hLaw j).integrable_iff.2 (integrable_disorder_id hexp)

theorem interval_value_family_properties (N : ℕ+) (η₀ : ℝ) (hη₀ : η₀ ≤ 1)
    (g : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ N.val → ℝ) :
    let A := {q : ℝ | ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧ q = g a b ha hab hb}
    A.Nonempty ∧ BddAbove A ∧
      ∀ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
        η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) →
          g a b ha hab hb ≤ sSup A := by
  dsimp only
  have hfin := finite_interval_value_family N.val η₀ g
  exact ⟨interval_value_family_nonempty N η₀ hη₀ g, hfin.bddAbove,
    fun a b ha hab hb hη => le_csSup hfin.bddAbove ⟨a, b, ha, hab, hb, hη, rfl⟩⟩



theorem integrable_interval_observables_of_iid {d N : ℕ} {Ω : Type u}
    [MeasurableSpace Ω] (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (hexp : ∃ u : ℝ, 0 < u ∧ Integrable (fun x : ℝ => Real.exp (u * |x|)) ν)
    (β : ℝ≥0) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (t c r ε : ℝ) :
    Integrable (fun z => |Real.log
        (intervalPerturbedPartitionFunction hd β (fun j => ω j z) a b ha hab hb t /
          partitionFunction hd β (fun j => ω j z) N) /
        ((Finset.Icc a b).card : ℝ) - c|) P ∧
    Integrable (fun z => ∑ s : WalkSteps d N,
        polymerPathProbability hd β (fun j => ω j z) N s *
        max (pathIntervalDisorderAverage hd (fun j => ω j z) a b ha hab hb s - r - ε) 0) P ∧
    Integrable (fun z => ∑ s : WalkSteps d N,
        if ε < |pathIntervalDisorderAverage hd (fun j => ω j z) a b ha hab hb s - r|
        then polymerPathProbability hd β (fun j => ω j z) N s else 0) P := by
  have hi := integrable_iid_coordinates ν P ω hLaw hexp
  exact ⟨integrable_interval_log_ratio_error hd P ω hi β a b ha hab hb t c,
    integrable_polymer_interval_upper_excess hd P ω hi β a b ha hab hb r ε,
    integrable_polymer_interval_deviation_probability hd P ω (fun j => (hLaw j).aemeasurable_fst)
      β a b ha hab hb r ε⟩

/-- Apply the finite-average estimate to the physical times 1 through N. -/
theorem integrable_log_partitionFunction_of_integrable {α : Type*} [MeasurableSpace α]
    {P : Measure α} {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    {ω : (ℕ+ × LatticeSite d) → α → ℝ}
    (hω : ∀ j, Integrable (ω j) P) (N : ℕ) :
    Integrable (fun z => Real.log (partitionFunction hd β (fun j => ω j z) N)) P := by
  let : NeZero d := ⟨hd.ne'⟩
  let f (s : WalkSteps d N) (z : α) : ℝ :=
    (β : ℝ) * ∑ k : ↥(Finset.Icc (1 : ℕ) N),
      ω ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
            (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
        walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2) z
  have hf (s : WalkSteps d N) : Integrable (f s) P :=
    (integrable_finsetSum Finset.univ (fun k _ => hω
      ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
            (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
        walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))).const_mul _
  have hcard : (Fintype.card (WalkSteps d N) : ℝ) = (2 * (d : ℝ)) ^ N := by
    simp only [WalkSteps, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  simpa only [f, partitionFunction, polymerPathWeight, hcard] using
    integrable_log_mean_exp hf


theorem measurable_intervalPerturbedPartitionFunction {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t : ℝ) :
    Measurable (fun ω : ℕ+ × LatticeSite d → ℝ =>
      intervalPerturbedPartitionFunction hd β ω a b ha hab hb t) := by
  unfold intervalPerturbedPartitionFunction
  fun_prop

theorem measurable_interval_log_ratio_error {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t c : ℝ) :
    Measurable (fun ω : ℕ+ × LatticeSite d → ℝ =>
      |Real.log (intervalPerturbedPartitionFunction hd β ω a b ha hab hb t /
        partitionFunction hd β ω N) / ((Finset.Icc a b).card : ℝ) - c|) := by
  simpa only [Real.norm_eq_abs, Pi.div_apply] using
    ((((measurable_intervalPerturbedPartitionFunction hd β a b ha hab hb t).div
      (measurable_partitionFunction hd β (fun j => measurable_pi_apply j) N)).log.div_const
      ((Finset.Icc a b).card : ℝ)).sub_const c).norm

theorem partitionFunction_zero {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) : partitionFunction hd β ω 0 = 1 := by
  have hw (s : WalkSteps d 0) : polymerPathWeight hd β ω s = 1 := by
    unfold polymerPathWeight
    rw [Real.exp_eq_one_iff]
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro k _
    have hk := Finset.mem_Icc.mp k.property
    omega
  change (∑ s : WalkSteps d 0, polymerPathWeight hd β ω s) / (2 * (d : ℝ)) ^ 0 = 1
  simp only [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    card_walkSteps, pow_zero, div_one]

/-- The exact finite Gibbs exponential identity, on the manuscript's physical
interval and at any real perturbation. -/
theorem polymer_interval_exp_moment_eq_partition_ratio {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t : ℝ) :
    (∑ s : WalkSteps d N, polymerPathProbability hd β ω N s *
      Real.exp ((t * ((Finset.Icc a b).card : ℝ)) *
        pathIntervalDisorderAverage hd ω a b ha hab hb s)) =
      intervalPerturbedPartitionFunction hd β ω a b ha hab hb t /
        partitionFunction hd β ω N := by
  have hm : ((Finset.Icc a b).card : ℝ) ≠ 0 := (interval_card_pos ha hab hb).ne'
  let W := ∑ s : WalkSteps d N, polymerPathWeight hd β ω s
  let K := ∑ s : WalkSteps d N, polymerPathWeight hd β ω s *
    Real.exp ((t * ((Finset.Icc a b).card : ℝ)) *
      pathIntervalDisorderAverage hd ω a b ha hab hb s)
  let D : ℝ := (2 * (d : ℝ)) ^ N
  have hW : W ≠ 0 := (sum_polymerPathWeight_pos hd β ω).ne'
  have hD : D ≠ 0 := by dsimp only [D]; positivity
  have hK : intervalPerturbedPartitionFunction hd β ω a b ha hab hb t = K / D := by
    unfold intervalPerturbedPartitionFunction
    apply congrArg (fun v : ℝ => v / D)
    apply Finset.sum_congr rfl
    intro s _
    change Real.exp _ = Real.exp _ * Real.exp _
    rw [← Real.exp_add]
    congr 1
    unfold pathIntervalDisorderAverage
    field_simp
  rw [hK]
  change (∑ s : WalkSteps d N, (polymerPathWeight hd β ω s / W) *
    Real.exp ((t * ((Finset.Icc a b).card : ℝ)) *
      pathIntervalDisorderAverage hd ω a b ha hab hb s)) = (K / D) / (W / D)
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  change K / W = (K / D) / (W / D)
  field_simp

theorem interval_sSup_nonneg (N : ℕ+) (η₀ : ℝ) (hη₀ : η₀ ≤ 1)
    (g : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ N.val → ℝ)
    (hg : ∀ a b ha hab hb, 0 ≤ g a b ha hab hb) :
    0 ≤ sSup {q : ℝ | ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧ q = g a b ha hab hb} := by
  obtain ⟨hne, hbd, hle⟩ := interval_value_family_properties N η₀ hη₀ g
  obtain ⟨q, a, b, ha, hab, hb, hη, rfl⟩ := hne
  exact (hg a b ha hab hb).trans (hle a b ha hab hb hη)

theorem interval_sSup_le (N : ℕ+) (η₀ : ℝ) (hη₀ : η₀ ≤ 1)
    (g : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ N.val → ℝ) (B : ℝ)
    (hB : ∀ a b ha hab hb, η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) →
      g a b ha hab hb ≤ B) :
    sSup {q : ℝ | ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧ q = g a b ha hab hb} ≤ B := by
  apply csSup_le (interval_value_family_nonempty N η₀ hη₀ g)
  rintro q ⟨a, b, ha, hab, hb, hη, rfl⟩
  exact hB a b ha hab hb hη

/-- Uniform interval estimates imply convergence of precisely the supremum
appearing in the frozen source declarations. -/
theorem tendsto_interval_sSup_zero (η₀ : ℝ) (hη₀ : η₀ ≤ 1)
    (g : ∀ N : ℕ+, ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ N.val → ℝ)
    (hg : ∀ N a b ha hab hb, 0 ≤ g N a b ha hab hb)
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ+ in atTop,
      ∀ a b ha hab hb, η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) →
        g N a b ha hab hb ≤ ε) :
    Tendsto (fun N : ℕ+ => sSup {q : ℝ |
      ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
        η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧ q = g N a b ha hab hb})
      atTop (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hlim (ε / 2) (half_pos hε)] with N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (interval_sSup_nonneg N η₀ hη₀ (g N) (hg N))]
  exact (interval_sSup_le N η₀ hη₀ (g N) (ε / 2) hN).trans_lt (half_lt_self hε)

end
end LeanPractice.PathOverlap.Internal
