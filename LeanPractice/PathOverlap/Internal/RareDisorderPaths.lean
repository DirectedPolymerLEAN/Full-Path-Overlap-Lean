module

public import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elementary tail and path-counting estimates under iid real disorder alone. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology

namespace LeanPractice.PathOverlap.Internal
@[expose] public section
universe u

theorem real_disorder_tail_tendsto_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Tendsto (fun K : ℝ => ν.real (Ioi K)) atTop (𝓝 0) := by
  have h (K : ℝ) : ν.real (Ioi K) = 1 - cdf ν K := by
    simpa only [compl_Iic, probReal_univ, cdf_eq_real] using
      (measureReal_compl (μ := ν) (s := Iic K) measurableSet_Iic)
  have hfun : (fun K : ℝ => ν.real (Ioi K)) = (fun K => 1 - cdf ν K) := funext h
  rw [hfun]
  simpa only [sub_self] using
    (tendsto_const_nhds.sub (tendsto_cdf_atTop ν) :
      Tendsto (fun K => 1 - cdf ν K) atTop (𝓝 (1 - 1)))

theorem mgf_disorder_exceedance (ν : Measure ℝ) [IsProbabilityMeasure ν] (K t : ℝ) :
    mgf (fun x : ℝ => if K < x then 1 else 0) ν t =
      1 + (Real.exp t - 1) * ν.real (Ioi K) := by
  have he : (fun x : ℝ => Real.exp (t * (if K < x then 1 else 0))) =
      (fun x => 1 + (Real.exp t - 1) * (Ioi K).indicator (fun _ : ℝ => 1) x) := by
    funext x
    by_cases hx : K < x
    · simp only [Set.indicator_apply, Set.mem_Ioi, hx, ite_true, mul_one]
      ring
    · simp only [Set.indicator_apply, Set.mem_Ioi, hx, ite_false, mul_zero, Real.exp_zero, add_zero]
  have hi : (∫ x : ℝ, (Ioi K).indicator (fun _ : ℝ => (1 : ℝ)) x ∂ν) = ν.real (Ioi K) :=
    integral_indicator_one measurableSet_Ioi
  change (∫ x, Real.exp (t * (if K < x then 1 else 0)) ∂ν) = _
  rw [he, integral_add (integrable_const (1 : ℝ))
    (((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    hi]

/-- The numerator in the approved maximal large-disorder path fraction. -/
noncomputable def pathDisorderExceedanceCount {d N : ℕ} (hd : 0 < d)
    (η : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) (K : ℝ) : ℝ :=
  ∑ k : ↥(Finset.Icc (1 : ℕ) N),
    if K < η ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
      walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2) then 1 else 0

/-- The exact finite maximum occurring in the approved inline definition of rho. -/
noncomputable def largeDisorderPathFraction {d : ℕ} (hd : 0 < d)
    (η : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) (K : ℝ) : ℝ :=
  letI : NeZero d := ⟨hd.ne'⟩
  (Finset.univ : Finset (WalkSteps d N.val)).sup' Finset.univ_nonempty
    (fun s => pathDisorderExceedanceCount hd η s K / (N.val : ℝ))

theorem pathDisorderExceedanceCount_nonneg {d N : ℕ} (hd : 0 < d)
    (η : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) (K : ℝ) :
    0 ≤ pathDisorderExceedanceCount hd η s K := by
  apply Finset.sum_nonneg
  intro k _
  split_ifs <;> norm_num

theorem pathDisorderExceedanceCount_le {d N : ℕ} (hd : 0 < d)
    (η : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) (K : ℝ) :
    pathDisorderExceedanceCount hd η s K ≤ (N : ℝ) := by
  calc
    _ ≤ ∑ _k : ↥(Finset.Icc (1 : ℕ) N), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      split_ifs <;> norm_num
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]

theorem measurable_pathDisorderExceedanceCount {Ω : Type u} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0 < d) {X : (ℕ+ × LatticeSite d) → Ω → ℝ}
    (hm : ∀ j, Measurable (X j)) (s : WalkSteps d N) (K : ℝ) :
    Measurable (fun z => pathDisorderExceedanceCount hd (fun j => X j z) s K) := by
  apply Finset.measurable_sum
  intro k _
  exact (measurable_const : Measurable (fun _ : Ω => (1 : ℝ))).piecewise
    (measurableSet_lt measurable_const (hm _)) measurable_const

theorem largeDisorderPathFraction_nonneg {d : ℕ} (hd : 0 < d)
    (η : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) (K : ℝ) :
    0 ≤ largeDisorderPathFraction hd η N K := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨s, hs⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (WalkSteps d N.val)).Nonempty)
  exact (div_nonneg (pathDisorderExceedanceCount_nonneg hd η s K) (Nat.cast_nonneg N.val)).trans
    (Finset.le_sup' (fun s : WalkSteps d N.val => pathDisorderExceedanceCount hd η s K /
      (N.val : ℝ)) hs)

theorem largeDisorderPathFraction_le_one {d : ℕ} (hd : 0 < d)
    (η : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) (K : ℝ) :
    largeDisorderPathFraction hd η N K ≤ 1 := by
  let : NeZero d := ⟨hd.ne'⟩
  apply Finset.sup'_le
  intro s _
  exact (div_le_one (Nat.cast_pos.mpr N.property)).2
    (pathDisorderExceedanceCount_le hd η s K)

theorem measurable_largeDisorderPathFraction {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) {X : (ℕ+ × LatticeSite d) → Ω → ℝ}
    (hm : ∀ j, Measurable (X j)) (N : ℕ+) (K : ℝ) :
    Measurable (fun z => largeDisorderPathFraction hd (fun j => X j z) N K) := by
  let : NeZero d := ⟨hd.ne'⟩
  let f (s : WalkSteps d N.val) (z : Ω) :=
    pathDisorderExceedanceCount hd (fun j => X j z) s K / (N.val : ℝ)
  have hf (s : WalkSteps d N.val) : Measurable (f s) :=
    (measurable_pathDisorderExceedanceCount hd hm s K).div_const _
  have h := Finset.measurable_sup' (s := Finset.univ) Finset.univ_nonempty (fun s _ => hf s)
  have heq : (Finset.univ.sup' Finset.univ_nonempty f) =
      (fun z => largeDisorderPathFraction hd (fun j => X j z) N K) := by
    funext z
    exact Finset.sup'_apply _ _ z
  rw [← heq]
  exact h


theorem aemeasurable_pathDisorderExceedanceCount {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {d N : ℕ} (hd : 0 < d) {X : (ℕ+ × LatticeSite d) → Ω → ℝ}
    (hm : ∀ j, AEMeasurable (X j) P) (s : WalkSteps d N) (K : ℝ) :
    AEMeasurable (fun z => pathDisorderExceedanceCount hd (fun j => X j z) s K) P :=
  (measurable_pathDisorderExceedanceCount hd (fun j => measurable_pi_apply j) s K).comp_aemeasurable
    (aemeasurable_pi_iff.2 hm)

theorem aemeasurable_largeDisorderPathFraction {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (hd : 0 < d) {X : (ℕ+ × LatticeSite d) → Ω → ℝ}
    (hm : ∀ j, AEMeasurable (X j) P) (N : ℕ+) (K : ℝ) :
    AEMeasurable (fun z => largeDisorderPathFraction hd (fun j => X j z) N K) P :=
  (measurable_largeDisorderPathFraction hd (fun j => measurable_pi_apply j) N K).comp_aemeasurable
    (aemeasurable_pi_iff.2 hm)

theorem integrable_largeDisorderPathFraction {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d)
    {X : (ℕ+ × LatticeSite d) → Ω → ℝ} (hm : ∀ j, AEMeasurable (X j) P) (N : ℕ+) (K : ℝ) :
    Integrable (fun z => largeDisorderPathFraction hd (fun j => X j z) N K) P := by
  apply (integrable_const (1 : ℝ)).mono'
    (aemeasurable_largeDisorderPathFraction hd hm N K).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (largeDisorderPathFraction_nonneg hd _ N K)]
    exact largeDisorderPathFraction_le_one hd _ N K

theorem mgf_pathDisorderExceedanceCount {Ω : Type u} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun X P)
    (hLaw : ∀ j, IdentDistrib (X j) id P ν) (s : WalkSteps d N) (K t : ℝ) :
    mgf (fun z => pathDisorderExceedanceCount hd (fun j => X j z) s K) P t =
      (1 + (Real.exp t - 1) * ν.real (Ioi K)) ^ N := by
  let j (k : ↥(Finset.Icc (1 : ℕ) N)) : ℕ+ × LatticeSite d :=
    ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
      walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)
  have hj : Function.Injective j := by
    intro k l h
    apply Subtype.ext
    exact congrArg (fun a : ℕ+ × LatticeSite d => a.1.val) h
  let f (x : ℝ) : ℝ := if K < x then 1 else 0
  have hf : Measurable f :=
    (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ))).piecewise
      measurableSet_Ioi measurable_const
  let Y (k : ↥(Finset.Icc (1 : ℕ) N)) (z : Ω) := f (X (j k) z)
  have hY : iIndepFun Y P := (hi.precomp hj).comp (fun _ => f) (fun _ => hf)
  have hYL (k : ↥(Finset.Icc (1 : ℕ) N)) : IdentDistrib (Y k) f P ν :=
    (hLaw (j k)).comp hf
  have h := hY.mgf_sum₀ (fun k => (hYL k).aemeasurable_fst) Finset.univ (t := t)
  change mgf (∑ k, Y k) P t = ∏ k, mgf (Y k) P t at h
  have hsum : (∑ k, Y k) =
      (fun z => pathDisorderExceedanceCount hd (fun i => X i z) s K) := by
    funext z
    exact Finset.sum_apply z Finset.univ Y
  rw [hsum] at h
  calc
    _ = ∏ k, mgf (Y k) P t := h
    _ = ∏ _k : ↥(Finset.Icc (1 : ℕ) N), mgf f ν t :=
      Finset.prod_congr rfl (fun k _ => mgf_congr_of_identDistrib _ _ (hYL k) t)
    _ = mgf f ν t ^ N := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Nat.card_Icc, Nat.add_sub_cancel]
    _ = _ := by rw [show mgf f ν t = _ from mgf_disorder_exceedance ν K t]

theorem measure_largeDisorderPathFraction_gt_le {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun X P)
    (hLaw : ∀ j, IdentDistrib (X j) id P ν) (N : ℕ+) (K α t : ℝ) (ht : 0 ≤ t) :
    P.real {z | α < largeDisorderPathFraction hd (fun j => X j z) N K} ≤
      ((2 * (d : ℝ)) * Real.exp (-t * α) *
        (1 + (Real.exp t - 1) * ν.real (Ioi K))) ^ N.val := by
  let : NeZero d := ⟨hd.ne'⟩
  let C (s : WalkSteps d N.val) (z : Ω) :=
    pathDisorderExceedanceCount hd (fun j => X j z) s K
  let G := 1 + (Real.exp t - 1) * ν.real (Ioi K)
  have hInt (s : WalkSteps d N.val) : Integrable (fun z => Real.exp (t * C s z)) P := by
    apply (integrable_const (Real.exp (t * (N.val : ℝ)))).mono'
      (((aemeasurable_pathDisorderExceedanceCount hd
        (fun j => (hLaw j).aemeasurable_fst) s K).const_mul t).exp.aestronglyMeasurable)
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (pathDisorderExceedanceCount_le hd (fun j => X j z) s K) ht)
  have hPath (s : WalkSteps d N.val) :
      P.real {z | α * (N.val : ℝ) ≤ C s z} ≤ (Real.exp (-t * α) * G) ^ N.val := by
    have h := measure_ge_le_exp_mul_mgf (μ := P) (X := C s) (α * (N.val : ℝ)) ht (hInt s)
    rw [show mgf (C s) P t = G ^ N.val from mgf_pathDisorderExceedanceCount hd ν P X hi hLaw s K t] at h
    have he : -t * (α * (N.val : ℝ)) = (N.val : ℝ) * (-t * α) := by ring
    simpa only [he, Real.exp_nat_mul, mul_pow] using h
  have hsub : {z | α < largeDisorderPathFraction hd (fun j => X j z) N K} ⊆
      ⋃ s : WalkSteps d N.val, {z | α * (N.val : ℝ) ≤ C s z} := by
    intro z hz
    have hz' : α < (Finset.univ : Finset (WalkSteps d N.val)).sup' Finset.univ_nonempty
        (fun s => C s z / (N.val : ℝ)) := hz
    obtain ⟨s, _hs, hs⟩ := (Finset.lt_sup'_iff
      (s := (Finset.univ : Finset (WalkSteps d N.val)))
      (f := fun s => C s z / (N.val : ℝ)) (a := α) Finset.univ_nonempty).mp hz'
    exact mem_iUnion.mpr ⟨s, ((lt_div_iff₀ (Nat.cast_pos.mpr N.property)).mp hs).le⟩
  calc
    _ ≤ P.real (⋃ s : WalkSteps d N.val, {z | α * (N.val : ℝ) ≤ C s z}) := measureReal_mono hsub
    _ ≤ ∑ s : WalkSteps d N.val, P.real {z | α * (N.val : ℝ) ≤ C s z} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _s : WalkSteps d N.val, (Real.exp (-t * α) * G) ^ N.val :=
      Finset.sum_le_sum (fun s _ => hPath s)
    _ = (2 * (d : ℝ)) ^ N.val * (Real.exp (-t * α) * G) ^ N.val := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_walkSteps]
    _ = _ := by rw [← mul_pow]; congr 1; ring


theorem integral_largeDisorderPathFraction_le_tail {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d)
    {X : (ℕ+ × LatticeSite d) → Ω → ℝ} (hm : ∀ j, AEMeasurable (X j) P)
    (N : ℕ+) (K α : ℝ) (hα : 0 ≤ α) :
    (∫ z, largeDisorderPathFraction hd (fun j => X j z) N K ∂P) ≤
      α + P.real {z | α < largeDisorderPathFraction hd (fun j => X j z) N K} := by
  let A := {z | α < largeDisorderPathFraction hd (fun j => X j z) N K}
  have hA : NullMeasurableSet A P :=
    (aemeasurable_largeDisorderPathFraction hd hm N K).nullMeasurableSet_preimage measurableSet_Ioi
  have hi : Integrable (A.indicator (fun _ : Ω => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator₀ hA
  have he : (∫ z, A.indicator (fun _ : Ω => (1 : ℝ)) z ∂P) = P.real A := by
    rw [integral_indicator₀ hA, setIntegral_const, smul_eq_mul, mul_one]
  have hb : Integrable (fun z => α + A.indicator (fun _ : Ω => (1 : ℝ)) z) P :=
    (integrable_const α).add hi
  calc
    _ ≤ ∫ z, (α + A.indicator (fun _ : Ω => (1 : ℝ)) z) ∂P := by
      apply integral_mono (integrable_largeDisorderPathFraction hd hm N K) hb
      intro z
      change largeDisorderPathFraction hd (fun j => X j z) N K ≤
        α + A.indicator (fun _ : Ω => (1 : ℝ)) z
      by_cases hz : z ∈ A
      · rw [Set.indicator_of_mem hz]
        exact (largeDisorderPathFraction_le_one hd (fun j => X j z) N K).trans
          (le_add_of_nonneg_left hα)
      · rw [Set.indicator_of_notMem hz, add_zero]
        exact le_of_not_gt hz
    _ = _ := by
      rw [integral_add (integrable_const α) hi, integral_const, probReal_univ, one_smul, he]

theorem integral_largeDisorderPathFraction_le {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun X P)
    (hLaw : ∀ j, IdentDistrib (X j) id P ν) (N : ℕ+) (K α t : ℝ)
    (hα : 0 ≤ α) (ht : 0 ≤ t) :
    (∫ z, largeDisorderPathFraction hd (fun j => X j z) N K ∂P) ≤
      α + ((2 * (d : ℝ)) * Real.exp (-t * α) *
        (1 + (Real.exp t - 1) * ν.real (Ioi K))) ^ N.val :=
  (integral_largeDisorderPathFraction_le_tail hd (fun j => (hLaw j).aemeasurable_fst) N K α hα).trans
    (add_le_add (le_refl α) (measure_largeDisorderPathFraction_gt_le hd ν P X hi hLaw N K α t ht))


theorem exists_uniform_largeDisorderPathFraction_bound {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun X P)
    (hLaw : ∀ j, IdentDistrib (X j) id P ν) (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ N : ℕ+,
      (∫ z, largeDisorderPathFraction hd (fun j => X j z) N K ∂P) ≤ ε := by
  let α : ℝ := min (ε / 4) (1 / 4)
  have hα : 0 < α := lt_min (div_pos hε (by norm_num)) (by norm_num)
  have hαε : α ≤ ε / 4 := min_le_left _ _
  have hαquarter : α ≤ 1 / 4 := min_le_right _ _
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hd)
  have hRatio : (1 : ℝ) < (4 * (d : ℝ)) / α :=
    (lt_div_iff₀ hα).2 (by linarith only [hd1, hαquarter])
  have hRatioPos : 0 < (4 * (d : ℝ)) / α :=
    div_pos (mul_pos (by norm_num) hdR) hα
  let t := Real.log ((4 * (d : ℝ)) / α) / α
  have ht : 0 < t := div_pos (Real.log_pos hRatio) hα
  have htα : t * α = Real.log ((4 * (d : ℝ)) / α) := div_mul_cancel₀ _ hα.ne'
  have hexp : Real.exp (-t * α) = α / (4 * (d : ℝ)) := by
    rw [neg_mul, htα, Real.exp_neg, Real.exp_log hRatioPos, inv_div]
  have hscale : (2 * (d : ℝ)) * Real.exp (-t * α) = α / 2 := by
    rw [hexp]
    field_simp
    ring
  have hg : Tendsto (fun K : ℝ => 1 + (Real.exp t - 1) * ν.real (Ioi K)) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.add ((real_disorder_tail_tendsto_zero ν).const_mul (Real.exp t - 1)))
  have hg₂ : ∀ᶠ K : ℝ in atTop, 1 + (Real.exp t - 1) * ν.real (Ioi K) ≤ 2 :=
    (hg.eventually (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num))).mono (fun _ h => h.le)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hg₂
  refine ⟨K₀, fun K hK N => ?_⟩
  let G := 1 + (Real.exp t - 1) * ν.real (Ioi K)
  let B := (2 * (d : ℝ)) * Real.exp (-t * α) * G
  have hG : 0 ≤ G := by
    rw [show G = mgf (fun x : ℝ => if K < x then 1 else 0) ν t from
      (mgf_disorder_exceedance ν K t).symm]
    exact mgf_nonneg
  have hB : B = (α / 2) * G := by dsimp only [B]; rw [hscale]
  have hB₀ : 0 ≤ B := hB ▸ mul_nonneg (div_nonneg hα.le (by norm_num)) hG
  have hBα : B ≤ α := by
    calc
      _ = (α / 2) * G := hB
      _ ≤ (α / 2) * 2 := mul_le_mul_of_nonneg_left (hK₀ K hK) (div_nonneg hα.le (by norm_num))
      _ = α := by ring
  have hB₁ : B ≤ 1 := hBα.trans (hαquarter.trans (by norm_num))
  have hpow : B ^ N.val ≤ B := by
    calc
      _ = B ^ ((N.val - 1) + 1) := congrArg (fun n : ℕ => B ^ n)
        (Nat.sub_add_cancel (show 1 ≤ N.val from Nat.succ_le_of_lt N.property)).symm
      _ = B ^ (N.val - 1) * B := pow_succ _ _
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right (pow_le_one₀ hB₀ hB₁) hB₀
      _ = B := one_mul _
  calc
    _ ≤ α + B ^ N.val := integral_largeDisorderPathFraction_le hd ν P X hi hLaw N K α t hα.le ht.le
    _ ≤ α + α := add_le_add (le_refl α) (hpow.trans hBα)
    _ ≤ ε := by linarith only [hαε, hε]

theorem sup_integral_largeDisorderPathFraction_tendsto_zero {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun X P)
    (hLaw : ∀ j, IdentDistrib (X j) id P ν) :
    Tendsto (fun K : ℝ => sSup (Set.range (fun N : ℕ+ =>
      ∫ z, largeDisorderPathFraction hd (fun j => X j z) N K ∂P))) atTop (𝓝 0) := by
  have hbdd (K : ℝ) : BddAbove (Set.range (fun N : ℕ+ =>
      ∫ z, largeDisorderPathFraction hd (fun j => X j z) N K ∂P)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨N, rfl⟩
    calc
      _ ≤ ∫ _ : Ω, (1 : ℝ) ∂P := integral_mono
        (integrable_largeDisorderPathFraction hd (fun j => (hLaw j).aemeasurable_fst) N K)
        (integrable_const (1 : ℝ))
        (fun z => largeDisorderPathFraction_le_one hd (fun j => X j z) N K)
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hnn (K : ℝ) : 0 ≤ sSup (Set.range (fun N : ℕ+ =>
      ∫ z, largeDisorderPathFraction hd (fun j => X j z) N K ∂P)) :=
    (integral_nonneg (fun z => largeDisorderPathFraction_nonneg hd (fun j => X j z) (1 : ℕ+) K)).trans
      (le_csSup (hbdd K) ⟨(1 : ℕ+), rfl⟩)
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  obtain ⟨K₀, hK₀⟩ := exists_uniform_largeDisorderPathFraction_bound hd ν P X hi hLaw
    (ε / 2) (div_pos hε (by norm_num))
  filter_upwards [eventually_ge_atTop K₀] with K hK
  have hsup : sSup (Set.range (fun N : ℕ+ =>
      ∫ z, largeDisorderPathFraction hd (fun j => X j z) N K ∂P)) ≤ ε / 2 := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨N, rfl⟩
    exact hK₀ K hK N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn K)]
  exact hsup.trans_lt (by linarith only [hε])


end
end LeanPractice.PathOverlap.Internal
