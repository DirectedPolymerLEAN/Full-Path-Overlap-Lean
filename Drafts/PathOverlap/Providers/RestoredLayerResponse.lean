module
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Order.LeftRightNhds
import Drafts.PathOverlap.Frozen.WeightedSumLogLoss
import LeanPractice.PathOverlap.Internal.QuantitativeResponse.Scalar
import LeanPractice.PathOverlap.Internal.QuantitativeResponse.Layer
import LeanPractice.PathOverlap.Internal.CountableWeightedSums
import LeanPractice.PathOverlap.Internal.CountableWeightedSumLog
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the countable logarithmic-loss estimate to one finite layer.
The negative log has a single integrable majorant up to the finite endpoint. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u v
namespace LeanPractice.PathOverlap.Internal
public section

theorem restored_layer_cost_and_log_loss_le_response : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (_hmean : (∫ x, x ∂ν) = 0)
  (_hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (_hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (βmin βmax : ℝ) (_hmin : 0 < βmin) (_hmax : βmin ≤ βmax)
  (_hfin : βmax ∈ integrableExpSet id ν),
  ∃ C : ℝ, 0 < C ∧
    ∀ (β : ℝ) (_hβ : β ∈ Icc βmin βmax)
      (_hint : β ∈ interior (integrableExpSet id ν))
      (ι : Type v) [Fintype ι]
      (π : ι → ℝ) (_hπ : ∀ i, 0 ≤ π i) (_hsum : ∑ i, π i = 1)
      (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : ι → Ω → ℝ) (_hind : iIndepFun ω P)
      (_hlaw : ∀ i, IdentDistrib (ω i) id P ν),
    let X : ι → Ω → ℝ := fun i z => π i * Real.exp (β * ω i z - cgf id ν β)
    let Z : Ω → ℝ := fun z => ∑ i, X i z
    let Q : ι → Ω → ℝ := fun i z => X i z / Z z
    let B : ℝ := ∑ i, ∫ z, (X i z) ^ 2 / (1 + X i z) ∂P
    let L : Ω → ℝ := fun z => ∑ i, (deriv (cgf id ν) β - ω i z) * Q i z
    (∀ z, 0 < Z z) ∧
    (∀ i, Integrable (fun z => (X i z) ^ 2 / (1 + X i z)) P) ∧
    Integrable (fun z => Real.log (Z z)) P ∧ Integrable L P ∧
    B ≤ C * (∫ z, L z ∂P) ∧
    -(∫ z, Real.log (Z z) ∂P) ≤ C * (∫ z, L z ∂P)
) := by
  intro ν _ hm hs he r v hr hrv hv
  obtain ⟨C,hC,hcost⟩ := restored_layer_cost_le_response.{u,v} ν hm hs he r v hr hrv hv
  let g (x : ℝ) := |1 + mgf id ν v| + v * |x|
  let K := ∫ x, g x ∂ν
  have hvpos := hr.trans_le hrv
  have hgi : Integrable g ν :=
    (integrable_const _).add ((integrable_id_of_second_moment_one ν hs).abs.const_mul v)
  have hg (x : ℝ) : 0 ≤ g x := add_nonneg (abs_nonneg _) (mul_nonneg hvpos.le (abs_nonneg _))
  have hk : 0 ≤ K := integral_nonneg hg
  let D := 6 + 76 * K
  have hD : 1 ≤ D := by dsimp only [D]; linarith only [hk]
  refine ⟨D * C, mul_pos (zero_lt_one.trans_le hD) hC, ?_⟩
  intro β hβ hint ι _ π hπ hsum Ω _ P _ ω hind hlaw X Z Q B L
  obtain ⟨hpos, hterm, hlog, hL, hB⟩ :=
    hcost β hβ hint ι π hπ hsum Ω P ω hind hlaw
  have hβ0 := hr.trans_le hβ.1
  have hi := interior_subset hint
  have hl := QuantitativeResponse.cgf_le_envelope hβ0.le hβ.2 hi hv
  let y (x : ℝ) := Real.exp (β*x - cgf id ν β)
  let Y (i : ι) (z : Ω) := y (ω i z)
  have hy : Measurable y := by unfold y; fun_prop
  have hlawY (i : ι) : IdentDistrib (Y i) y P ν := (hlaw i).comp hy
  have hY : iIndepFun Y P := hind.comp (fun _ => y) (fun _ => hy)
  have hYi (i : ι) : Integrable (Y i) P :=
    (hlawY i).integrable_iff.mpr (normalized_exp_integrable ν β hi)
  have hYm (i : ι) : (∫ z, Y i z ∂P) = 1 :=
    (hlawY i).integral_eq.trans (integral_normalized_exp ν β hi)
  let l (x : ℝ) := max 0 (-Real.log (y x))
  have hml : Measurable l := measurable_const.max hy.log.neg
  have hdom (x : ℝ) : l x ≤ g x := by
    unfold l y
    rw [Real.log_exp]
    refine max_le (hg x) ?_
    have hx : -(β*x) ≤ v * |x| := by
      rw [← mul_neg]
      exact (mul_le_mul_of_nonneg_left (neg_le_abs x) hβ0.le).trans
        (mul_le_mul_of_nonneg_right hβ.2 (abs_nonneg x))
    dsimp only [g]
    linarith only [hx, hl.trans (le_abs_self _)]
  have hli : Integrable l ν := by
    refine hgi.mono' hml.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (le_max_left 0 (-Real.log (y x)))]
    exact hdom x
  have hli' (i : ι) : Integrable (fun z => max 0 (-Real.log (Y i z))) P :=
    ((hlaw i).comp hml).integrable_iff.mpr hli
  have hlb (i : ι) : (∫ z, max 0 (-Real.log (Y i z)) ∂P) ≤ K :=
    ((hlaw i).comp hml).integral_eq.trans_le (integral_mono hli hgi hdom)
  have hsπ : HasSum π (1 : ℝ) := by rw [← hsum]; exact hasSum_fintype π
  have hloss : -(∫ z, Real.log (Z z) ∂P) ≤ D * B := by
    have h := (weighted_sum_log_loss_le_truncated_quadratic K ι π hπ hsπ Ω P Y hY
      (fun i => Eventually.of_forall fun _ => Real.exp_pos _) hYi hYm hli' hlb).2.2.2.2.2
    simpa only [tsum_fintype] using h
  have hB0 : 0 ≤ B := by
    apply Finset.sum_nonneg
    intro i _
    refine integral_nonneg fun z => ?_
    have hX : 0 ≤ X i z := mul_nonneg (hπ i) (Real.exp_pos _).le
    positivity
  have hu : D * B ≤ D * C * (∫ z, L z ∂P) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hB (zero_le_one.trans hD)
  exact ⟨hpos,hterm,hlog,hL,(le_mul_of_one_le_left hB0 hD).trans hu,hloss.trans hu⟩

end
end LeanPractice.PathOverlap.Internal
