module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A formalisation of Lemma 3.4 of Path_Overlap_v3. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

universe u

namespace LeanPractice.PathOverlap

noncomputable section

private def siteWeight (ν : Measure ℝ) (β x : ℝ) : ℝ :=
  Real.exp (β * x - cgf id ν β)

private theorem siteWeight_pos (ν : Measure ℝ) (β x : ℝ) : 0 < siteWeight ν β x :=
  Real.exp_pos _

private theorem measurable_siteWeight (ν : Measure ℝ) (β : ℝ) :
    Measurable (siteWeight ν β) := by
  unfold siteWeight
  fun_prop

private theorem siteWeight_integrable (ν : Measure ℝ) (β : ℝ)
    (hβ : β ∈ integrableExpSet id ν) : Integrable (siteWeight ν β) ν := by
  have hInt : Integrable (fun x : ℝ => Real.exp (β * id x)) ν :=
    integrable_of_mem_integrableExpSet hβ
  change Integrable (fun x : ℝ => Real.exp (β * x - cgf id ν β)) ν
  simpa only [Real.exp_sub, id_eq] using hInt.div_const (Real.exp (cgf id ν β))

private theorem siteWeight_integral_eq_one (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hβ : β ∈ integrableExpSet id ν) : (∫ x, siteWeight ν β x ∂ν) = 1 := by
  have hInt : Integrable (fun x : ℝ => Real.exp (β * id x)) ν :=
    integrable_of_mem_integrableExpSet hβ
  have hmgf : 0 < mgf id ν β := mgf_pos hInt
  simp only [siteWeight, Real.exp_sub, exp_cgf hInt]
  rw [integral_div]
  exact div_self hmgf.ne'

private def negLog (x : ℝ) : ℝ := max 0 (-Real.log x)

private theorem measurable_negLog : Measurable negLog := by
  unfold negLog
  exact measurable_const.max (Real.measurable_log.neg)

private theorem negLog_nonneg (x : ℝ) : 0 ≤ negLog x := le_max_left _ _

private theorem integrable_of_ae_nonneg_le {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℝ} (hg : Integrable g P)
    (hf : AEMeasurable f P) (h₀ : ∀ᵐ x ∂P, 0 ≤ f x) (hle : ∀ᵐ x ∂P, f x ≤ g x) :
    Integrable f P :=
  hg.mono' hf.aestronglyMeasurable (by
    filter_upwards [h₀, hle] with x hx hxy
    rwa [Real.norm_of_nonneg hx])

private theorem exists_small_integral_excess {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → ℝ} (hD : Integrable D P) (hD₀ : ∀ x, 0 ≤ D x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 1 ≤ L ∧ (∫ x, max (D x - L) 0 ∂P) ≤ δ := by
  have ht : Tendsto (fun L : ℝ => ∫ x, max (D x - L) 0 ∂P) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := P)
      (l := atTop) (F := fun (L : ℝ) x => max (D x - L) 0) (f := fun _ => (0 : ℝ))
      D (Eventually.of_forall fun L =>
        ((hD.aemeasurable.sub_const L).max aemeasurable_const).aestronglyMeasurable) ?_ hD ?_
    · simpa only [integral_zero] using h
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
      exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ hL) (hD₀ x)
    · exact Eventually.of_forall fun x =>
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop (D x)] with L hL
          exact (max_eq_right (sub_nonpos.mpr hL)).symm)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 δ hδ)
  exact ⟨max 1 L₀, le_max_left _ _, (hL₀ _ (le_max_right _ _)).le⟩

/-- The uniform truncation and negative-log estimates used in the weighted-sum proof. -/
private theorem siteWeight_uniform_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
    (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
      ∃ L : ℝ, 1 ≤ L ∧ ∀ β ∈ Icc βmin βmax,
        Integrable (fun x => negLog (siteWeight ν β x) ^ 2) ν ∧
        (∫ x, negLog (siteWeight ν β x) ^ 2 ∂ν) ≤ K ∧
        (∫ x, min (siteWeight ν β x) L ∂ν) ≥ 1 - δ := by
  have hx2 : Integrable (fun x : ℝ => x ^ 2) ν := by
    by_contra h
    rw [integral_undef h] at hsecond
    exact zero_ne_one hsecond
  have hx : Integrable (id : ℝ → ℝ) ν := by
    obtain ⟨a, ha, h_exp⟩ := hexp
    refine (h_exp.div_const a).mono' aemeasurable_id.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    change |x| ≤ Real.exp (a * |x|) / a
    apply (le_div_iff₀ ha).2
    calc
      |x| * a = a * |x| := mul_comm _ _
      _ ≤ a * |x| + 1 := le_add_of_nonneg_right zero_le_one
      _ ≤ _ := Real.add_one_le_exp _
  have hβmax : βmax ∈ integrableExpSet id ν :=
    interior_subset (hI ⟨hmax.le, le_rfl⟩)
  let D : ℝ → ℝ := fun x => 1 + Real.exp (βmax * x)
  have hD₀ (x : ℝ) : 0 ≤ D x := add_nonneg zero_le_one (Real.exp_nonneg _)
  have hD : Integrable D ν :=
    (integrable_const (1 : ℝ)).add (integrable_of_mem_integrableExpSet hβmax)
  let M : ℝ := ∫ x, D x ∂ν
  have hM : 0 ≤ M := integral_nonneg hD₀
  have hmgf (β : ℝ) (hβ : β ∈ Icc βmin βmax) : 1 ≤ mgf id ν β := by
    have hE := integrable_of_mem_integrableExpSet (interior_subset (hI hβ))
    have hint : Integrable (fun x : ℝ => 1 + β * id x) ν :=
      (integrable_const (1 : ℝ)).add (hx.const_mul β)
    have hle : (∫ x : ℝ, 1 + β * id x ∂ν) ≤ mgf id ν β :=
      integral_mono hint hE (fun x => by
        rw [add_comm]
        exact Real.add_one_le_exp (β * id x))
    rw [integral_add (integrable_const _) (hx.const_mul β), integral_const,
      integral_const_mul, show (∫ x, id x ∂ν) = 0 from hmean] at hle
    simpa using hle
  have hexp_le (β : ℝ) (hβ : β ∈ Icc βmin βmax) (x : ℝ) : Real.exp (β * x) ≤ D x := by
    change Real.exp (β * x) ≤ 1 + Real.exp (βmax * x)
    by_cases hx₀ : 0 ≤ x
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβ.2 hx₀)).trans
        (le_add_of_nonneg_left zero_le_one)
    · have hβ₀ := hmin.le.trans hβ.1
      have he := Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hβ₀ (le_of_not_ge hx₀))
      rw [Real.exp_zero] at he
      exact he.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
  have hw_le (β : ℝ) (hβ : β ∈ Icc βmin βmax) (x : ℝ) : siteWeight ν β x ≤ D x := by
    have hlog : 0 ≤ cgf id ν β := Real.log_nonneg (hmgf β hβ)
    exact (Real.exp_le_exp.mpr (sub_le_self _ hlog)).trans (hexp_le β hβ x)
  refine ⟨2 * βmax ^ 2 + 2 * M ^ 2, by positivity, fun δ hδ => ?_⟩
  obtain ⟨L, hL, htail⟩ := exists_small_integral_excess hD hD₀ hδ
  refine ⟨L, hL, fun β hβ => ?_⟩
  have hβdom : β ∈ integrableExpSet id ν := interior_subset (hI hβ)
  have hw := siteWeight_integrable ν β hβdom
  have hw₁ := siteWeight_integral_eq_one ν β hβdom
  have hlog_le : cgf id ν β ≤ M := by
    have he := integrable_of_mem_integrableExpSet hβdom
    have hmgf_le : mgf id ν β ≤ M := integral_mono he hD (hexp_le β hβ)
    exact (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one (hmgf β hβ))).trans
      (by linarith)
  have hbound (x : ℝ) : negLog (siteWeight ν β x) ^ 2 ≤
      2 * βmax ^ 2 * x ^ 2 + 2 * M ^ 2 := by
    have hneg : negLog (siteWeight ν β x) ≤ βmax * |x| + M := by
      unfold negLog siteWeight
      rw [Real.log_exp]
      apply max_le (add_nonneg (mul_nonneg (hmin.le.trans (hmax.le)) (abs_nonneg x)) hM)
      have ha := mul_le_mul_of_nonneg_left (neg_le_abs x) (hmin.le.trans hβ.1)
      have hb := mul_le_mul_of_nonneg_right hβ.2 (abs_nonneg x)
      linarith
    have hs := pow_le_pow_left₀ (negLog_nonneg _) hneg 2
    rw [← sq_abs x]
    nlinarith [sq_nonneg (βmax * |x| - M)]
  have hbound_int : Integrable (fun x : ℝ => 2 * βmax ^ 2 * x ^ 2 + 2 * M ^ 2) ν :=
    (hx2.const_mul _).add (integrable_const _)
  have hn_int : Integrable (fun x => negLog (siteWeight ν β x) ^ 2) ν := by
    refine hbound_int.mono' ((measurable_negLog.comp (measurable_siteWeight ν β)).pow_const 2
      ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound x
  refine ⟨hn_int, ?_, ?_⟩
  · have h := integral_mono hn_int hbound_int hbound
    rw [integral_add (hx2.const_mul _) (integrable_const _), integral_const_mul, hsecond] at h
    simpa using h
  · have hL₀ : 0 ≤ L := zero_le_one.trans hL
    have hw₀ (x : ℝ) := (siteWeight_pos ν β x).le
    have hm := (measurable_siteWeight ν β).aemeasurable (μ := ν)
    have h_excess : Integrable (fun x => max (siteWeight ν β x - L) 0) ν :=
      integrable_of_ae_nonneg_le hw ((hm.sub_const L).max aemeasurable_const)
        (Eventually.of_forall fun _ => le_max_right _ _)
        (Eventually.of_forall fun x => max_le (sub_le_self _ hL₀) (hw₀ x))
    have hD_excess : Integrable (fun x => max (D x - L) 0) ν :=
      integrable_of_ae_nonneg_le hD ((hD.aemeasurable.sub_const L).max aemeasurable_const)
        (Eventually.of_forall fun _ => le_max_right _ _)
        (Eventually.of_forall fun x => max_le (sub_le_self _ hL₀) (hD₀ x))
    have hle := integral_mono h_excess hD_excess
      (fun x => max_le_max_right 0 (sub_le_sub_right (hw_le β hβ x) L))
    have hmin_int : Integrable (fun x => min (siteWeight ν β x) L) ν :=
      integrable_of_ae_nonneg_le hw (hm.min aemeasurable_const)
        (Eventually.of_forall fun x => le_min (hw₀ x) hL₀)
        (Eventually.of_forall fun _ => min_le_left _ _)
    have hadd : (∫ x, min (siteWeight ν β x) L ∂ν) +
        (∫ x, max (siteWeight ν β x - L) 0 ∂ν) = 1 := by
      rw [← integral_add hmin_int h_excess, ← hw₁]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change min (siteWeight ν β x) L + max (siteWeight ν β x - L) 0 = siteWeight ν β x
        rcases le_total (siteWeight ν β x) L with h | h
        · simp only [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
        · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
          ring
    linarith [hle.trans htail]

private theorem integral_weighted_sum {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (π : Fin n → ℝ) (Y : Fin n → Ω → ℝ)
    (hY : ∀ i, Integrable (Y i) P) :
    (∫ ω, ∑ i, π i * Y i ω ∂P) = ∑ i, π i * (∫ ω, Y i ω ∂P) := by
  rw [integral_finsetSum Finset.univ (fun i _ => (hY i).const_mul (π i))]
  simp only [integral_const_mul]

/-- The variance and mean bounds for the truncated sum. -/
private theorem weighted_truncation_bounds {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (π : Fin n → ℝ)
    (hπ₀ : ∀ i, 0 ≤ π i) (hπ : (∑ i, π i) = 1)
    (Y : Fin n → Ω → ℝ) (hYint : ∀ i, Integrable (Y i) P)
    (hY₁ : ∀ i, (∫ ω, Y i ω ∂P) = 1)
    (hYpos : ∀ᵐ ω ∂P, ∀ i, 0 < Y i ω) (hYind : iIndepFun Y P)
    (L δ : ℝ) (hL : 1 ≤ L)
    (htrunc : ∀ i, 1 - δ ≤ ∫ ω, min (Y i ω) L ∂P) :
    let V : Ω → ℝ := fun ω => ∑ i, π i * min (Y i ω) L
    MemLp V 2 P ∧ 1 - δ ≤ (∫ ω, V ω ∂P) ∧ (∫ ω, V ω ∂P) ≤ 1 ∧
      variance V P ≤ L * ∑ i, π i ^ 2 := by
  let W : Fin n → Ω → ℝ := fun i ω => min (Y i ω) L
  let V : Ω → ℝ := fun ω => ∑ i, π i * W i ω
  change MemLp V 2 P ∧ 1 - δ ≤ (∫ ω, V ω ∂P) ∧ (∫ ω, V ω ∂P) ≤ 1 ∧
    variance V P ≤ L * ∑ i, π i ^ 2
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hWmeas (i : Fin n) : AEMeasurable (W i) P :=
    (hYint i).aemeasurable.min aemeasurable_const
  have hW₀ (i : Fin n) : ∀ᵐ ω ∂P, 0 ≤ W i ω := by
    filter_upwards [hYpos] with ω hω
    exact le_min (hω i).le hL₀
  have hWle (i : Fin n) (ω : Ω) : W i ω ≤ L := min_le_right _ _
  have hW2 (i : Fin n) : MemLp (W i) 2 P := by
    apply (memLp_two_iff_integrable_sq (hWmeas i).aestronglyMeasurable).2
    refine integrable_of_ae_nonneg_le (integrable_const (L ^ 2)) ((hWmeas i).pow_const 2)
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [hW₀ i] with ω hω
    exact pow_le_pow_left₀ hω (hWle i ω) 2
  have hWint (i : Fin n) : Integrable (W i) P := (hW2 i).integrable one_le_two
  have hWV (i : Fin n) : (∫ ω, W i ω ∂P) ≤ 1 := by
    rw [← hY₁ i]
    exact integral_mono (hWint i) (hYint i) (fun _ => min_le_left _ _)
  have hV2 : MemLp V 2 P := memLp_finsetSum Finset.univ (fun i _ => (hW2 i).const_mul (π i))
  refine ⟨hV2, ?_, ?_, ?_⟩
  · change 1 - δ ≤ ∫ ω, ∑ i, π i * W i ω ∂P
    rw [integral_weighted_sum π W hWint]
    calc
      1 - δ = ∑ i, π i * (1 - δ) := by rw [← Finset.sum_mul, hπ, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htrunc i) (hπ₀ i)
  · change (∫ ω, ∑ i, π i * W i ω ∂P) ≤ 1
    rw [integral_weighted_sum π W hWint, ← hπ]
    exact Finset.sum_le_sum fun i _ => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hWV i) (hπ₀ i)
  · have hWind : iIndepFun (fun i ω => π i * W i ω) P := by
      exact hYind.comp (fun i x => π i * min x L)
        (fun _ => measurable_const.mul (measurable_id.min measurable_const))
    have hvar (i : Fin n) : variance (W i) P ≤ L := by
      have hs : (∫ ω, W i ω ^ 2 ∂P) ≤ ∫ ω, L * W i ω ∂P := by
        apply integral_mono_ae (hW2 i).integrable_sq ((hWint i).const_mul L)
        filter_upwards [hW₀ i] with ω hω
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (hWle i ω) hω
      rw [integral_const_mul] at hs
      have hs' := mul_le_mul_of_nonneg_left (hWV i) hL₀
      rw [variance_eq_sub (hW2 i)]
      change (∫ ω, W i ω ^ 2 ∂P) - (∫ ω, W i ω ∂P) ^ 2 ≤ L
      linarith [sq_nonneg (∫ ω, W i ω ∂P)]
    calc
      variance V P = ∑ i, variance (fun ω => π i * W i ω) P := by
        have h := IndepFun.variance_sum (s := Finset.univ)
          (fun i _ => (hW2 i).const_mul (π i)) (fun _ _ _ _ hij => hWind.indepFun hij)
        convert h using 1
        congr 1
        ext ω
        simp only [V, Finset.sum_apply]
      _ ≤ ∑ i, (π i) ^ 2 * L := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [variance_const_mul]
        exact mul_le_mul_of_nonneg_left (hvar i) (sq_nonneg _)
      _ = L * ∑ i, (π i) ^ 2 := by rw [← Finset.sum_mul, mul_comm]

private theorem weighted_sum_pos {n : ℕ} {π y : Fin n → ℝ}
    (hπ₀ : ∀ i, 0 ≤ π i) (hπ : (∑ i, π i) = 1) (hy : ∀ i, 0 < y i) :
    0 < ∑ i, π i * y i := by
  obtain ⟨j, hj⟩ : ∃ i, 0 < π i := by
    by_contra! h
    have hsum : (∑ i, π i) ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    linarith
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hπ₀ i) (hy i).le)
    ⟨j, Finset.mem_univ _, mul_pos hj (hy j)⟩

private theorem neg_log_weighted_sum_le {n : ℕ} {π y : Fin n → ℝ}
    (hπ₀ : ∀ i, 0 ≤ π i) (hπ : (∑ i, π i) = 1) (hy : ∀ i, 0 < y i) :
    -Real.log (∑ i, π i * y i) ≤ ∑ i, π i * negLog (y i) := by
  have hlog := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := π) (p := y) (fun i _ => hπ₀ i) hπ
    (fun i _ => hy i)
  simp only [smul_eq_mul] at hlog
  calc
    -Real.log (∑ i, π i * y i) ≤ -(∑ i, π i * Real.log (y i)) := neg_le_neg hlog
    _ = ∑ i, π i * (-Real.log (y i)) := by simp only [Finset.sum_neg_distrib, mul_neg]
    _ ≤ ∑ i, π i * negLog (y i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hπ₀ i)

private theorem two_mul_le_div_sq_add_mul_sq (d a t : ℝ) (ht : 0 < t) :
    2 * d * a ≤ d ^ 2 / t + t * a ^ 2 := by
  calc
    2 * d * a ≤ (d ^ 2 + (t * a) ^ 2) / t := (le_div_iff₀ ht).2
      (by nlinarith [sq_nonneg (d - t * a)])
    _ = _ := by field_simp

private theorem neg_log_le_two_mul_abs_sub_one {z : ℝ} (hz : 1 / 2 ≤ z) :
    -Real.log z ≤ 2 * |z - 1| := by
  have hz₀ : 0 < z := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hz₀
  have hdiv : (1 - z) / z ≤ 2 * |z - 1| := by
    apply (div_le_iff₀ hz₀).2
    have h := mul_le_mul_of_nonneg_left hz (abs_nonneg (z - 1))
    have h' := neg_le_abs (z - 1)
    nlinarith
  rw [sub_div, div_self hz₀.ne', one_div] at hdiv
  linarith

/-- Control the logarithm by the variance of the truncated sum and the log moment. -/
private theorem weighted_neg_log_bounds {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (π : Fin n → ℝ)
    (hπ₀ : ∀ i, 0 ≤ π i) (hπ : (∑ i, π i) = 1)
    (Y : Fin n → Ω → ℝ) (hYint : ∀ i, Integrable (Y i) P)
    (hY₁ : ∀ i, (∫ ω, Y i ω ∂P) = 1)
    (hYpos : ∀ᵐ ω ∂P, ∀ i, 0 < Y i ω) (hYind : iIndepFun Y P)
    (L δ K t : ℝ) (hL : 1 ≤ L) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4) (ht : 0 < t)
    (htrunc : ∀ i, 1 - δ ≤ ∫ ω, min (Y i ω) L ∂P)
    (hneglog : ∀ i, Integrable (fun ω => negLog (Y i ω) ^ 2) P)
    (hlog_bound : ∀ i, (∫ ω, negLog (Y i ω) ^ 2 ∂P) ≤ K) :
    let Z : Ω → ℝ := fun ω => ∑ i, π i * Y i ω
    Integrable (fun ω => Real.log (Z ω)) P ∧
      0 ≤ -(∫ ω, Real.log (Z ω) ∂P) ∧
      -(∫ ω, Real.log (Z ω) ∂P) ≤
        2 * δ + t + 3 * ((L * ∑ i, π i ^ 2) / t) + 2 * t * K := by
  let Z : Ω → ℝ := fun ω => ∑ i, π i * Y i ω
  let V : Ω → ℝ := fun ω => ∑ i, π i * min (Y i ω) L
  let A : Ω → ℝ := fun ω => ∑ i, π i * negLog (Y i ω)
  let m : ℝ := ∫ ω, V ω ∂P
  let T : Ω → ℝ := fun ω => (V ω - m) ^ 2
  change Integrable (fun ω => Real.log (Z ω)) P ∧
      0 ≤ -(∫ ω, Real.log (Z ω) ∂P) ∧
      -(∫ ω, Real.log (Z ω) ∂P) ≤
        2 * δ + t + 3 * ((L * ∑ i, π i ^ 2) / t) + 2 * t * K
  have hZint : Integrable Z P := integrable_finsetSum Finset.univ (fun i _ => (hYint i).const_mul (π i))
  have hZ₁ : (∫ ω, Z ω ∂P) = 1 := by
    change (∫ ω, ∑ i, π i * Y i ω ∂P) = 1
    rw [integral_weighted_sum π Y hYint]
    simpa only [hY₁, mul_one] using hπ
  have hV : MemLp V 2 P ∧ 1 - δ ≤ m ∧ m ≤ 1 ∧ variance V P ≤ L * ∑ i, π i ^ 2 :=
    weighted_truncation_bounds π hπ₀ hπ Y hYint hY₁ hYpos hYind L δ hL htrunc
  obtain ⟨hV2, hmlo, hmhi, hVvar⟩ := hV
  have hT_int : Integrable T P := by
    have hcenter := hV2.sub (memLp_const (μ := P) m)
    simpa only [T, Pi.sub_apply] using hcenter.integrable_sq
  have hT_bound : (∫ ω, T ω ∂P) ≤ L * ∑ i, π i ^ 2 := by
    rw [variance_eq_integral hV2.aemeasurable] at hVvar
    exact hVvar
  have hA₀ (ω : Ω) : 0 ≤ A ω :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hπ₀ i) (negLog_nonneg _)
  have hA2 : MemLp A 2 P := by
    apply memLp_finsetSum Finset.univ
    intro i _
    have hm := measurable_negLog.comp_aemeasurable (hYint i).aemeasurable
    exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
      (hneglog i)).const_mul (π i)
  have hA_bound : (∫ ω, A ω ^ 2 ∂P) ≤ K := by
    have hsq (ω : Ω) : A ω ^ 2 ≤ ∑ i, π i * negLog (Y i ω) ^ 2 := by
      simpa only [A, smul_eq_mul] using
        (convexOn_pow (𝕜 := ℝ) 2).map_sum_le
          (t := Finset.univ) (w := π) (p := fun i => negLog (Y i ω))
          (fun i _ => hπ₀ i) hπ (fun i _ => negLog_nonneg _)
    have hint : Integrable (fun ω => ∑ i, π i * negLog (Y i ω) ^ 2) P :=
      integrable_finsetSum Finset.univ (fun i _ => (hneglog i).const_mul (π i))
    have h := integral_mono hA2.integrable_sq hint hsq
    rw [integral_weighted_sum π (fun i ω => negLog (Y i ω) ^ 2) hneglog] at h
    refine h.trans ?_
    calc
      (∑ i, π i * (∫ ω, negLog (Y i ω) ^ 2 ∂P)) ≤ ∑ i, π i * K :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlog_bound i) (hπ₀ i)
      _ = K := by rw [← Finset.sum_mul, hπ, one_mul]
  have hZlog_int : Integrable (fun ω => Real.log (Z ω)) P := by
    apply (hZint.add (hA2.integrable one_le_two)).mono'
      (Real.measurable_log.comp_aemeasurable hZint.aemeasurable).aestronglyMeasurable
    filter_upwards [hYpos] with ω hω
    have hp : 0 < Z ω := weighted_sum_pos hπ₀ hπ hω
    have hA : -Real.log (Z ω) ≤ A ω := neg_log_weighted_sum_le hπ₀ hπ hω
    have hlog := Real.log_le_sub_one_of_pos hp
    change ‖Real.log (Z ω)‖ ≤ Z ω + A ω
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith [hA₀ ω]⟩
  refine ⟨hZlog_int, ?_, ?_⟩
  · have hle : (∫ ω, Real.log (Z ω) ∂P) ≤ ∫ ω, Z ω - 1 ∂P := by
      apply integral_mono_ae hZlog_int (hZint.sub (integrable_const 1))
      filter_upwards [hYpos] with ω hω
      exact Real.log_le_sub_one_of_pos (weighted_sum_pos hπ₀ hπ hω)
    rw [integral_sub hZint (integrable_const 1), hZ₁] at hle
    simpa using (neg_nonneg.mpr (by simpa using hle) :
      0 ≤ -(∫ ω, Real.log (Z ω) ∂P))
  · let R : Ω → ℝ := fun ω => 2 * δ + t + 3 * (T ω / t) + 2 * t * A ω ^ 2
    have hRint : Integrable R P :=
      ((integrable_const _).add ((hT_int.div_const t).const_mul 3)).add
        (hA2.integrable_sq.const_mul (2 * t))
    have hpoint : ∀ᵐ ω ∂P, -Real.log (Z ω) ≤ R ω := by
      filter_upwards [hYpos] with ω hω
      let d := |V ω - m|
      have hd₀ : 0 ≤ d := abs_nonneg _
      -- If V is small, its deviation from its mean is at least 1/4.
      have hmain : -Real.log (Z ω) ≤ 2 * δ + 2 * d + 4 * d * A ω := by
        by_cases hVlarge : 1 / 2 ≤ V ω
        · have hVZ : V ω ≤ Z ω :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (min_le_left _ _) (hπ₀ i)
          have hlog := Real.log_le_log (by linarith : 0 < V ω) hVZ
          have habs : |V ω - 1| ≤ d + δ := by
            calc
              |V ω - 1| = |(V ω - m) + (m - 1)| := by congr 1; ring
              _ ≤ d + |m - 1| := abs_add_le _ _
              _ ≤ d + δ := by rw [abs_of_nonpos (sub_nonpos.mpr hmhi)]; linarith
          have hgood := neg_log_le_two_mul_abs_sub_one hVlarge
          have hpos := mul_nonneg hd₀ (hA₀ ω)
          linarith
        · have hdev : 1 / 4 ≤ d := by
            have h := neg_le_abs (V ω - m)
            change -(V ω - m) ≤ d at h
            linarith [lt_of_not_ge hVlarge]
          have hprod := mul_le_mul_of_nonneg_right hdev (hA₀ ω)
          have hlog : -Real.log (Z ω) ≤ A ω := neg_log_weighted_sum_le hπ₀ hπ hω
          linarith
      have h2 := two_mul_le_div_sq_add_mul_sq d 1 t ht
      have h3 := two_mul_le_div_sq_add_mul_sq d (A ω) t ht
      have hs : d ^ 2 = T ω := sq_abs _
      rw [hs, one_pow, mul_one, mul_one] at h2
      rw [hs] at h3
      change -Real.log (Z ω) ≤ 2 * δ + t + 3 * (T ω / t) + 2 * t * A ω ^ 2
      linarith only [hmain, h2, h3]
    have hle := integral_mono_ae hZlog_int.neg hRint hpoint
    change (∫ ω, -Real.log (Z ω) ∂P) ≤
      ∫ ω, 2 * δ + t + 3 * (T ω / t) + 2 * t * A ω ^ 2 ∂P at hle
    have hRleft : Integrable (fun ω : Ω => 2 * δ + t + 3 * (T ω / t)) P :=
      (integrable_const _).add ((hT_int.div_const t).const_mul 3)
    rw [integral_neg, integral_add hRleft (hA2.integrable_sq.const_mul (2 * t)),
      integral_add (integrable_const _) ((hT_int.div_const t).const_mul 3),
      integral_const, integral_const_mul, integral_div, integral_const_mul] at hle
    have hT_div := div_le_div_of_nonneg_right hT_bound ht.le
    have hA_prod := mul_le_mul_of_nonneg_left hA_bound (by positivity : 0 ≤ 2 * t)
    simp at hle
    linarith only [hle, hT_div, hA_prod]

/-- Compare the squared original probabilities with the expected squared restored probabilities. -/
private theorem squared_weights_le_expected_restored {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (π : Fin n → ℝ)
    (hπ₀ : ∀ i, 0 ≤ π i) (hπ : (∑ i, π i) = 1)
    (Y : Fin n → Ω → ℝ) (hYint : ∀ i, Integrable (Y i) P)
    (hY₁ : ∀ i, (∫ ω, Y i ω ∂P) = 1)
    (hYpos : ∀ᵐ ω ∂P, ∀ i, 0 < Y i ω)
    (L : ℝ) (hL : 1 ≤ L) (htrunc : ∀ i, 3 / 4 ≤ ∫ ω, min (Y i ω) L ∂P) :
    let Z : Ω → ℝ := fun ω => ∑ i, π i * Y i ω
    let q : Fin n → Ω → ℝ := fun i ω => π i * Y i ω / Z ω
    Integrable (fun ω => ∑ i, (q i ω) ^ 2) P ∧
      (∑ i, π i ^ 2) ≤ (8 * L) ^ 2 * (∫ ω, ∑ i, (q i ω) ^ 2 ∂P) := by
  let Z : Ω → ℝ := fun ω => ∑ i, π i * Y i ω
  let q : Fin n → Ω → ℝ := fun i ω => π i * Y i ω / Z ω
  change Integrable (fun ω => ∑ i, (q i ω) ^ 2) P ∧
    (∑ i, π i ^ 2) ≤ (8 * L) ^ 2 * (∫ ω, ∑ i, (q i ω) ^ 2 ∂P)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hZint : Integrable Z P := integrable_finsetSum Finset.univ (fun i _ => (hYint i).const_mul (π i))
  have hZ₁ : (∫ ω, Z ω ∂P) = 1 := by
    change (∫ ω, ∑ i, π i * Y i ω ∂P) = 1
    rw [integral_weighted_sum π Y hYint]
    simpa only [hY₁, mul_one] using hπ
  have hq_meas (i : Fin n) : AEMeasurable (q i) P :=
    ((hYint i).aemeasurable.const_mul (π i)).div hZint.aemeasurable
  have hq_mem (i : Fin n) (ω : Ω) (hω : ∀ j, 0 < Y j ω) : 0 ≤ q i ω ∧ q i ω ≤ 1 := by
    have hZpos : 0 < Z ω := weighted_sum_pos hπ₀ hπ hω
    refine ⟨div_nonneg (mul_nonneg (hπ₀ i) (hω i).le) hZpos.le, ?_⟩
    apply (div_le_one hZpos).2
    exact Finset.single_le_sum (fun j _ => mul_nonneg (hπ₀ j) (hω j).le) (Finset.mem_univ i)
  have hq_sq (i : Fin n) : Integrable (fun ω => (q i ω) ^ 2) P := by
    refine integrable_of_ae_nonneg_le (integrable_const 1) ((hq_meas i).pow_const 2)
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [hYpos] with ω hω
    simpa only [one_pow] using pow_le_pow_left₀ (hq_mem i ω hω).1 (hq_mem i ω hω).2 2
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => hq_sq i), ?_⟩
  rw [integral_finsetSum Finset.univ (fun i _ => hq_sq i), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hq2 := (memLp_two_iff_integrable_sq (hq_meas i).aestronglyMeasurable).2 (hq_sq i)
  have hqint := hq2.integrable one_le_two
  have hWint : Integrable (fun ω => min (Y i ω) L) P := by
    refine integrable_of_ae_nonneg_le (hYint i) ((hYint i).aemeasurable.min aemeasurable_const)
      ?_ (Eventually.of_forall fun _ => min_le_left _ _)
    filter_upwards [hYpos] with ω hω
    exact le_min (hω i).le hL₀
  -- Split at Z = 4 L to compare the original and restored probabilities.
  have hcmp : ∀ᵐ ω ∂P, π i * min (Y i ω) L ≤ 4 * L * q i ω + (π i / 4) * Z ω := by
    filter_upwards [hYpos] with ω hω
    have hZpos : 0 < Z ω := weighted_sum_pos hπ₀ hπ hω
    have hqi := (hq_mem i ω hω).1
    by_cases hZlarge : Z ω ≤ 4 * L
    · have hqZ : q i ω * Z ω = π i * Y i ω := div_mul_cancel₀ _ hZpos.ne'
      have hmul := mul_le_mul_of_nonneg_left hZlarge hqi
      have hmin := mul_le_mul_of_nonneg_left (min_le_left (Y i ω) L) (hπ₀ i)
      have hright := mul_nonneg (div_nonneg (hπ₀ i) (by norm_num : (0 : ℝ) ≤ 4)) hZpos.le
      linarith
    · have hmin := mul_le_mul_of_nonneg_left (min_le_right (Y i ω) L) (hπ₀ i)
      have hmul := mul_le_mul_of_nonneg_left (le_of_not_ge hZlarge) (hπ₀ i)
      have hright := mul_nonneg (by linarith : 0 ≤ 4 * L) hqi
      linarith
  have h := integral_mono_ae (hWint.const_mul (π i))
    ((hqint.const_mul (4 * L)).add (hZint.const_mul (π i / 4))) hcmp
  change (∫ ω, π i * min (Y i ω) L ∂P) ≤
    (∫ ω, 4 * L * q i ω + (π i / 4) * Z ω ∂P) at h
  rw [integral_const_mul, integral_add (hqint.const_mul (4 * L))
    (hZint.const_mul (π i / 4)), integral_const_mul, integral_const_mul, hZ₁, mul_one] at h
  have htr := mul_le_mul_of_nonneg_left (htrunc i) (hπ₀ i)
  have hπle : π i ≤ 8 * L * (∫ ω, q i ω ∂P) := by linarith
  have hv := variance_nonneg (q i) P
  rw [variance_eq_sub hq2] at hv
  change 0 ≤ (∫ ω, (q i ω) ^ 2 ∂P) - (∫ ω, q i ω ∂P) ^ 2 at hv
  calc
    π i ^ 2 ≤ (8 * L * (∫ ω, q i ω ∂P)) ^ 2 := pow_le_pow_left₀ (hπ₀ i) hπle 2
    _ = (8 * L) ^ 2 * (∫ ω, q i ω ∂P) ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_nonneg.mp hv) (sq_nonneg _)

/-- Lemma 3.4 of Path_Overlap_v3. The constant is chosen before the temperature,
the probability vector, and the independent copies. -/
public theorem Internal.weighted_sum_log_defect
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0)
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
    (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (β : ℝ), β ∈ Icc βmin βmax →
      let Yβ : ℝ → ℝ := fun x => Real.exp (β * x - cgf id ν β)
      ∀ (n : ℕ) (π : Fin n → ℝ), (∀ i, 0 ≤ π i) → (∑ i, π i) = 1 →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : Fin n → Ω → ℝ),
        iIndepFun Y P →
        (∀ i, IdentDistrib (Y i) Yβ P ν) →
        let Z : Ω → ℝ := fun ω => ∑ i, π i * Y i ω
        let q : Fin n → Ω → ℝ := fun i ω => π i * Y i ω / Z ω
        0 ≤ -(∫ ω, Real.log (Z ω) ∂P) ∧
          -(∫ ω, Real.log (Z ω) ∂P) ≤ ε + B * (∫ ω, ∑ i, (q i ω) ^ 2 ∂P) := by
  obtain ⟨K, hK, hbounds⟩ := siteWeight_uniform_bounds ν hmean hsecond hexp βmin βmax hmin hmax hI
  let δ : ℝ := min (1 / 4) (ε / 4)
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ ≤ 1 / 4 := min_le_left _ _
  obtain ⟨L, hL, huniform⟩ := hbounds δ hδpos
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let t : ℝ := ε / (2 * (1 + 2 * K))
  have ht : 0 < t := by dsimp only [t]; positivity
  let B : ℝ := 3 * (L / t) * (8 * L) ^ 2
  refine ⟨B, by dsimp only [B]; positivity, ?_⟩
  intro β hβ Yβ n π hπ₀ hπ Ω mΩ P hP Y hYind hY
  let Z : Ω → ℝ := fun ω => ∑ i, π i * Y i ω
  let q : Fin n → Ω → ℝ := fun i ω => π i * Y i ω / Z ω
  change 0 ≤ -(∫ ω, Real.log (Z ω) ∂P) ∧
    -(∫ ω, Real.log (Z ω) ∂P) ≤ ε + B * (∫ ω, ∑ i, (q i ω) ^ 2 ∂P)
  have hYlaw (i : Fin n) : IdentDistrib (Y i) (siteWeight ν β) P ν := hY i
  have hβdom := interior_subset (hI hβ)
  have hYint (i : Fin n) : Integrable (Y i) P :=
    (hYlaw i).integrable_iff.2 (siteWeight_integrable ν β hβdom)
  have hY₁ (i : Fin n) : (∫ ω, Y i ω ∂P) = 1 :=
    (hYlaw i).integral_eq.trans (siteWeight_integral_eq_one ν β hβdom)
  have hYpos : ∀ᵐ ω ∂P, ∀ i, 0 < Y i ω := by
    apply ae_all_iff.2
    intro i
    exact (hYlaw i).symm.ae_mem_snd (t := Ioi 0) measurableSet_Ioi
      (Eventually.of_forall (siteWeight_pos ν β))
  obtain ⟨hlogint, hlogbound, htrunc_mean⟩ := huniform β hβ
  have hlog_law (i : Fin n) :
      IdentDistrib (fun ω => negLog (Y i ω) ^ 2)
        (fun x => negLog (siteWeight ν β x) ^ 2) P ν :=
    (hYlaw i).comp (measurable_negLog.pow_const 2)
  have htrunc (i : Fin n) : 1 - δ ≤ ∫ ω, min (Y i ω) L ∂P := by
    have hlaw : IdentDistrib (fun ω => min (Y i ω) L)
        (fun x => min (siteWeight ν β x) L) P ν :=
      (hYlaw i).comp (measurable_id.min measurable_const)
    rw [hlaw.integral_eq]
    exact htrunc_mean
  obtain ⟨_, hlow, hhigh⟩ := weighted_neg_log_bounds π hπ₀ hπ Y hYint hY₁ hYpos hYind
    L δ K t hL hδpos.le hδ' ht htrunc
    (fun i => (hlog_law i).integrable_iff.2 hlogint)
    (fun i => (hlog_law i).integral_eq.le.trans hlogbound)
  have htrunc' (i : Fin n) : 3 / 4 ≤ ∫ ω, min (Y i ω) L ∂P :=
    (by linarith : (3 / 4 : ℝ) ≤ 1 - δ).trans (htrunc i)
  obtain ⟨_, hcompare⟩ := squared_weights_le_expected_restored π hπ₀ hπ Y hYint hY₁ hYpos L hL htrunc'
  refine ⟨hlow, hhigh.trans ?_⟩
  have hδ_ε : 2 * δ ≤ ε / 2 := by
    have h : δ ≤ ε / 4 := min_le_right _ _
    linarith
  have ht_ε : t + 2 * t * K = ε / 2 := by
    have hdenom : (1 + 2 * K : ℝ) ≠ 0 := by positivity
    dsimp only [t]
    field_simp
  calc
    2 * δ + t + 3 * ((L * ∑ i, π i ^ 2) / t) + 2 * t * K
      ≤ ε + 3 * ((L * ∑ i, π i ^ 2) / t) := by linarith
    _ = ε + (3 * (L / t)) * (∑ i, π i ^ 2) := by ring
    _ ≤ ε + (3 * (L / t)) * ((8 * L) ^ 2 * (∫ ω, ∑ i, (q i ω) ^ 2 ∂P)) := by
      have hmul := mul_le_mul_of_nonneg_left hcompare (show 0 ≤ 3 * (L / t) by positivity)
      linarith only [hmul]
    _ = ε + B * (∫ ω, ∑ i, (q i ω) ^ 2 ∂P) := by dsimp only [B]; ring

end
end LeanPractice.PathOverlap
