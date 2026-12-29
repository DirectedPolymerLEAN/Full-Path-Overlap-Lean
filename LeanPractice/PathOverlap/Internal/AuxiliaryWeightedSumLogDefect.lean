module

public import Drafts.PathOverlap.Frozen.AuxiliaryWeightUniformIntegrability
public import Drafts.PathOverlap.Frozen.AuxiliaryWeightNegativeLogSecondMoment
public import LeanPractice.PathOverlap.Internal.AuxiliaryOneSite
import Drafts.PathOverlap.Frozen.AuxiliaryNormalizedWeightUniformBounds
import all LeanPractice.PathOverlap.Internal.WeightedSumLogDefect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A log-defect constant uniform over the bounded perturbations. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section
universe u

theorem auxiliary_weight_uniform_truncation
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (τ : ℝ) (hτ : 0 < τ) (hτβ : τ < β.val)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t ∈ Icc (-τ) τ,
      1 - δ ≤ ∫ x, min (auxiliaryNormalizedWeight ν β t x) L ∂ν := by
  have hUI := LeanPractice.PathOverlap.uniformIntegrable_auxiliaryNormalizedWeight ν β τ hτ hτβ
  have hY (t : ℝ) (ht : t ∈ Icc (-τ) τ) : Integrable (auxiliaryNormalizedWeight ν β t) ν :=
    memLp_one_iff_integrable.1 (hUI.memLp ⟨t, ht⟩)
  have h0 : (0 : ℝ) ∈ Icc (-τ) τ := ⟨neg_nonpos.2 hτ.le, hτ.le⟩
  let G : ℝ → ℝ := fun x => Real.exp (2 * τ) * auxiliaryNormalizedWeight ν β 0 x
  have hG : Integrable G ν := (hY 0 h0).const_mul _
  have hG0 (x : ℝ) : 0 ≤ G x :=
    (mul_pos (Real.exp_pos _) (auxiliaryNormalizedWeight_pos ν β 0 x)).le
  obtain ⟨L, hL, htail⟩ := exists_small_integral_excess hG hG0 hδ
  refine ⟨L, hL, ?_⟩
  intro t ht
  have hE : Integrable (fun x => max (auxiliaryNormalizedWeight ν β t x - L) 0) ν :=
    ((hY t ht).sub (integrable_const L)).sup (integrable_const 0)
  have hGE : Integrable (fun x => max (G x - L) 0) ν :=
    (hG.sub (integrable_const L)).sup (integrable_const 0)
  have he : (∫ x, max (auxiliaryNormalizedWeight ν β t x - L) 0 ∂ν) ≤ δ :=
    (integral_mono hE hGE (fun x => max_le_max
      (sub_le_sub_right (LeanPractice.PathOverlap.auxiliary_normalized_weight_uniform_bounds
        ν β τ hτ hτβ t ht x).2.1 L) le_rfl)).trans htail
  have hi : (∫ x, min (auxiliaryNormalizedWeight ν β t x) L ∂ν) =
      1 - ∫ x, max (auxiliaryNormalizedWeight ν β t x - L) 0 ∂ν := by
    have hp (x : ℝ) : min (auxiliaryNormalizedWeight ν β t x) L =
        auxiliaryNormalizedWeight ν β t x - max (auxiliaryNormalizedWeight ν β t x - L) 0 := by
      by_cases h : auxiliaryNormalizedWeight ν β t x ≤ L
      · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), sub_zero]
      · rw [min_eq_right (le_of_not_ge h), max_eq_left (sub_nonneg.2 (le_of_not_ge h))]
        ring
    simp_rw [hp]
    rw [integral_sub (hY t ht) hE, integral_auxiliaryNormalizedWeight]
  rw [hi]
  linarith only [he]

theorem uniform_auxiliary_weight_log_defect_fin
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsecond : Integrable (fun x : ℝ => x ^ 2) ν)
    (β : AdmissibleTemperature ν) (τ : ℝ) (hτ : 0 < τ) (hτβ : τ < β.val)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc (-τ) τ,
      ∀ (n : ℕ) (π : Fin n → ℝ), (∀ i, 0 ≤ π i) → (∑ i, π i) = 1 →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : Fin n → Ω → ℝ), iIndepFun Y P →
        (∀ i, IdentDistrib (Y i) (auxiliaryNormalizedWeight ν β t) P ν) →
        let Z : Ω → ℝ := fun z => ∑ i, π i * Y i z
        let q : Fin n → Ω → ℝ := fun i z => π i * Y i z / Z z
        Integrable (fun z => Real.log (Z z)) P ∧
        0 ≤ -(∫ z, Real.log (Z z) ∂P) ∧
          -(∫ z, Real.log (Z z) ∂P) ≤ ε + B * (∫ z, ∑ i, (q i z) ^ 2 ∂P) := by
  obtain ⟨K, hK, hmom⟩ :=
    LeanPractice.PathOverlap.auxiliary_normalized_weight_negative_log_second_moment_bound
      ν hsecond β τ hτ hτβ
  have hbounds (t : ℝ) (ht : t ∈ Icc (-τ) τ) :
      Integrable (fun x => negLog (auxiliaryNormalizedWeight ν β t x) ^ 2) ν ∧
      (∫ x, negLog (auxiliaryNormalizedWeight ν β t x) ^ 2 ∂ν) ≤ K := by
    simpa only [negLog, max_comm] using hmom t ht
  let δ : ℝ := min (1 / 4) (ε / 4)
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ ≤ 1 / 4 := min_le_left _ _
  obtain ⟨L, hL, huniform⟩ := auxiliary_weight_uniform_truncation ν β τ hτ hτβ δ hδpos
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let s : ℝ := ε / (2 * (1 + 2 * K))
  have hs : 0 < s := by dsimp only [s]; positivity
  let B : ℝ := 3 * (L / s) * (8 * L) ^ 2
  refine ⟨B, by dsimp only [B]; positivity, ?_⟩
  intro t ht n π hπ₀ hπ Ω mΩ P hP Y hYind hY
  let Z : Ω → ℝ := fun z => ∑ i, π i * Y i z
  let q : Fin n → Ω → ℝ := fun i z => π i * Y i z / Z z
  change Integrable (fun z => Real.log (Z z)) P ∧
    0 ≤ -(∫ z, Real.log (Z z) ∂P) ∧
    -(∫ z, Real.log (Z z) ∂P) ≤ ε + B * (∫ z, ∑ i, (q i z) ^ 2 ∂P)
  have hYlaw (i : Fin n) : IdentDistrib (Y i) (auxiliaryNormalizedWeight ν β t) P ν := hY i
  have hYint (i : Fin n) : Integrable (Y i) P :=
    (hYlaw i).integrable_iff.2 (integrable_auxiliaryNormalizedWeight ν β t)
  have hY₁ (i : Fin n) : (∫ z, Y i z ∂P) = 1 :=
    (hYlaw i).integral_eq.trans (integral_auxiliaryNormalizedWeight ν β t)
  have hYpos : ∀ᵐ z ∂P, ∀ i, 0 < Y i z := by
    apply ae_all_iff.2
    intro i
    exact (hYlaw i).symm.ae_mem_snd (t := Ioi 0) measurableSet_Ioi
      (Eventually.of_forall (auxiliaryNormalizedWeight_pos ν β t))
  obtain ⟨hlogint, hlogbound⟩ := hbounds t ht
  have htrunc_mean := huniform t ht
  have hlog_law (i : Fin n) :
      IdentDistrib (fun ω => negLog (Y i ω) ^ 2)
        (fun x => negLog (auxiliaryNormalizedWeight ν β t x) ^ 2) P ν :=
    (hYlaw i).comp (measurable_negLog.pow_const 2)
  have htrunc (i : Fin n) : 1 - δ ≤ ∫ ω, min (Y i ω) L ∂P := by
    have hlaw : IdentDistrib (fun ω => min (Y i ω) L)
        (fun x => min (auxiliaryNormalizedWeight ν β t x) L) P ν :=
      (hYlaw i).comp (measurable_id.min measurable_const)
    rw [hlaw.integral_eq]
    exact htrunc_mean
  obtain ⟨hZlog, hlow, hhigh⟩ := weighted_neg_log_bounds π hπ₀ hπ Y hYint hY₁ hYpos hYind
    L δ K s hL hδpos.le hδ' hs htrunc
    (fun i => (hlog_law i).integrable_iff.2 hlogint)
    (fun i => (hlog_law i).integral_eq.le.trans hlogbound)
  have htrunc' (i : Fin n) : 3 / 4 ≤ ∫ ω, min (Y i ω) L ∂P :=
    (by linarith : (3 / 4 : ℝ) ≤ 1 - δ).trans (htrunc i)
  obtain ⟨_, hcompare⟩ := squared_weights_le_expected_restored π hπ₀ hπ Y hYint hY₁ hYpos L hL htrunc'
  refine ⟨hZlog, hlow, hhigh.trans ?_⟩
  have hδ_ε : 2 * δ ≤ ε / 2 := by
    have h : δ ≤ ε / 4 := min_le_right _ _
    linarith
  have hs_ε : s + 2 * s * K = ε / 2 := by
    have hdenom : (1 + 2 * K : ℝ) ≠ 0 := by positivity
    dsimp only [s]
    field_simp
  calc
    2 * δ + s + 3 * ((L * ∑ i, π i ^ 2) / s) + 2 * s * K
      ≤ ε + 3 * ((L * ∑ i, π i ^ 2) / s) := by linarith
    _ = ε + (3 * (L / s)) * (∑ i, π i ^ 2) := by ring
    _ ≤ ε + (3 * (L / s)) * ((8 * L) ^ 2 * (∫ ω, ∑ i, (q i ω) ^ 2 ∂P)) := by
      have hmul := mul_le_mul_of_nonneg_left hcompare (show 0 ≤ 3 * (L / s) by positivity)
      linarith only [hmul]
    _ = ε + B * (∫ ω, ∑ i, (q i ω) ^ 2 ∂P) := by dsimp only [B]; ring


theorem uniform_auxiliary_weight_log_defect_fintype
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsecond : Integrable (fun x : ℝ => x ^ 2) ν)
    (β : AdmissibleTemperature ν) (τ : ℝ) (hτ : 0 < τ) (hτβ : τ < β.val)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc (-τ) τ,
      ∀ (ι : Type) [Fintype ι] (π : ι → ℝ), (∀ i, 0 ≤ π i) → (∑ i, π i) = 1 →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : ι → Ω → ℝ), iIndepFun Y P →
        (∀ i, IdentDistrib (Y i) (auxiliaryNormalizedWeight ν β t) P ν) →
        let Z : Ω → ℝ := fun z => ∑ i, π i * Y i z
        Integrable (fun z => Real.log (Z z)) P ∧
        0 ≤ -(∫ z, Real.log (Z z) ∂P) ∧
          -(∫ z, Real.log (Z z) ∂P) ≤
            ε + B * (∫ z, ∑ i, (π i * Y i z / Z z) ^ 2 ∂P) := by
  obtain ⟨B, hB, h⟩ := uniform_auxiliary_weight_log_defect_fin.{u}
    ν hsecond β τ hτ hτβ ε hε
  refine ⟨B, hB, ?_⟩
  intro t ht ι _ π hπ₀ hπ Ω _ P _ Y hind hLaw
  let e := (Fintype.equivFin ι).symm
  have hπ' : (∑ j : Fin (Fintype.card ι), π (e j)) = 1 := (e.sum_comp π).trans hπ
  have hZ (z : Ω) :
      (∑ j : Fin (Fintype.card ι), π (e j) * Y (e j) z) = ∑ i, π i * Y i z :=
    e.sum_comp (fun i => π i * Y i z)
  have hr := h t ht (Fintype.card ι) (fun j => π (e j)) (fun j => hπ₀ (e j)) hπ'
    Ω P (fun j => Y (e j)) (hind.precomp e.injective) (fun j => hLaw (e j))
  dsimp only at hr ⊢
  simp_rw [hZ] at hr
  refine ⟨hr.1, hr.2.1, ?_⟩
  convert hr.2.2 using 3
  apply integral_congr_ae
  exact Eventually.of_forall fun z =>
    (e.sum_comp (fun i => (π i * Y i z / (∑ j, π j * Y j z)) ^ 2)).symm

end
end LeanPractice.PathOverlap.Internal
