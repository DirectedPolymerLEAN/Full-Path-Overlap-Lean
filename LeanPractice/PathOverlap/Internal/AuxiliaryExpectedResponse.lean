module

public import LeanPractice.PathOverlap.Internal.AuxiliaryFiniteDerivative
public import LeanPractice.PathOverlap.Internal.AuxiliaryScalarResponse
import all LeanPractice.PathOverlap.Internal.FreeEnergyDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Condition on all sites except one, then sum the bounded response over layers. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

private theorem integrable_auxiliary_site_response {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t : ℝ)
    {X : (ℕ × LatticeSite d) → α → ℝ} (hm : ∀ j, Measurable (X j))
    (k : Fin N) (x : LatticeSite d) (m : ℝ) :
    let φ : ℝ → ℝ := fun u => β.val * u + t * boundedDisorderObservable u
    let μ := ν.map φ
    let γ : AdmissibleTemperature μ :=
      ⟨1, zero_lt_one, auxiliary_image_law_one_mem_integrableExpSet ν β t⟩
    Integrable (fun z => (m - boundedDisorderObservable (X (k.val, x) z)) *
      polymerMarginal hd μ γ (fun j => φ (X j z)) k x) P := by
  intro φ μ γ
  have hφ : Measurable φ := (continuous_auxiliary_site_energy β.val t).measurable
  have hmZ (j) : Measurable (fun z => φ (X j z)) := hφ.comp (hm j)
  have hmH := continuous_boundedDisorderObservable.measurable.comp (hm (k.val, x))
  have hiH : Integrable (fun z => boundedDisorderObservable (X (k.val, x) z)) P :=
    (integrable_const (1 : ℝ)).mono' hmH.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs] using abs_boundedDisorderObservable_le_one (X (k.val, x) z))
  refine ((integrable_const m).sub hiH).abs.mono'
    (((measurable_const.sub hmH).mul (measurable_polymerMarginal hd μ γ hmZ k x)).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  have hq := polymerMarginal_bounds hd μ γ (fun j => φ (X j z)) k x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hq.2

private theorem expected_auxiliary_site_response {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t : ℝ)
    {X : (ℕ × LatticeSite d) → α → ℝ} (hm : ∀ j, Measurable (X j))
    (hind : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (k : Fin N) (x : LatticeSite d) (c m : ℝ)
    (hScalar : ∀ A C : ℝ, 0 ≤ A → 0 ≤ C → 0 < A + C →
      let Y := auxiliaryNormalizedWeight ν β t
      let q (u : ℝ) := A * Y u / (C + A * Y u)
      c * (∫ u, q u ^ 2 ∂ν) ≤ ∫ u, (m - boundedDisorderObservable u) * q u ∂ν) :
    let φ : ℝ → ℝ := fun u => β.val * u + t * boundedDisorderObservable u
    let μ := ν.map φ
    let γ : AdmissibleTemperature μ :=
      ⟨1, zero_lt_one, auxiliary_image_law_one_mem_integrableExpSet ν β t⟩
    c * (∫ z, (polymerMarginal hd μ γ (fun j => φ (X j z)) k x) ^ 2 ∂P) ≤
      ∫ z, (m - boundedDisorderObservable (X (k.val, x) z)) *
        polymerMarginal hd μ γ (fun j => φ (X j z)) k x ∂P := by
  intro φ μ γ
  have hφ : Measurable φ := (continuous_auxiliary_site_energy β.val t).measurable
  let j : ℕ × LatticeSite d := (k.val, x)
  let S : Set (ℕ × LatticeSite d) := {j}
  let Xr : (ℕ × LatticeSite d) → α × α → ℝ := refresh S X
  have hmZ (i) : Measurable (fun w : α × α => φ (Xr i w)) := hφ.comp (measurable_refresh S hm i)
  let O (w : α × α) := (polymerMarginal hd μ γ (fun i => φ (Xr i w)) k x) ^ 2
  let H (w : α × α) := (m - boundedDisorderObservable (Xr j w)) *
    polymerMarginal hd μ γ (fun i => φ (Xr i w)) k x
  have hO : Integrable O (P.prod P) := integrable_marginal_sq hd μ γ hmZ k x
  have hH : Integrable H (P.prod P) :=
    integrable_auxiliary_site_response hd ν β t (measurable_refresh S hm) k x m
  have hmarg : Measurable (fun e : (ℕ × LatticeSite d) → ℝ =>
      polymerMarginal hd μ γ (fun i => φ (e i)) k x) :=
    measurable_polymerMarginal hd μ γ (fun i => hφ.comp (measurable_pi_apply i)) k x
  have hDist := identDistrib_refresh S hm hind
  have hEqO : (∫ z, (polymerMarginal hd μ γ (fun i => φ (X i z)) k x) ^ 2 ∂P) =
      ∫ w, O w ∂(P.prod P) := (hDist.comp (hmarg.pow_const 2)).integral_eq
  have hEqH : (∫ z, (m - boundedDisorderObservable (X j z)) *
      polymerMarginal hd μ γ (fun i => φ (X i z)) k x ∂P) = ∫ w, H w ∂(P.prod P) :=
    (hDist.comp (((measurable_const : Measurable (fun _ : (ℕ × LatticeSite d) → ℝ => m)).sub
      (continuous_boundedDisorderObservable.measurable.comp (measurable_pi_apply j))).mul hmarg)).integral_eq
  have hInner (z : α) : c * (∫ z', O (z, z') ∂P) ≤ ∫ z', H (z, z') ∂P := by
    obtain ⟨A, C, hA, hC, hAC, hrepr⟩ :=
      marginal_replaceSite hd μ γ (fun i => φ (X i z)) k x
    let Y := auxiliaryNormalizedWeight ν β t
    let q (u : ℝ) := A * Y u / (C + A * Y u)
    have hRep (z' : α) : (fun i => φ (Xr i (z, z'))) =
        replaceSite j (φ (X j z')) (fun i => φ (X i z)) := by
      funext i
      by_cases hj : i = j
      · simp only [Xr, S, refresh, replaceSite, Set.mem_singleton_iff, hj, ite_true]
      · simp only [Xr, S, refresh, replaceSite, Set.mem_singleton_iff, hj, ite_false]
    have hweight (u : ℝ) : siteFactor μ γ (φ u) = Y u := by
      change Real.exp (1 * φ u - cgf id μ 1) = _
      rw [one_mul, show cgf id μ 1 = auxiliaryAnnealedFreeEnergy ν β t from
        cgf_auxiliary_image_law_one ν β t]
      rfl
    have hQ (z' : α) : polymerMarginal hd μ γ (fun i => φ (Xr i (z, z'))) k x = q (X j z') := by
      rw [hRep, hrepr, hweight]
    have hXr (z' : α) : Xr j (z, z') = X j z' := by
      simp only [Xr, S, refresh, Set.mem_singleton_iff, ite_true]
    have hMq : Measurable q := by
      unfold q Y auxiliaryNormalizedWeight
      have hh := continuous_boundedDisorderObservable.measurable
      fun_prop
    have hMh : Measurable (fun u : ℝ => (m - boundedDisorderObservable u) * q u) :=
      (measurable_const.sub continuous_boundedDisorderObservable.measurable).mul hMq
    have hQlaw : (∫ z', q (X j z') ^ 2 ∂P) = ∫ u, q u ^ 2 ∂ν :=
      ((hLaw j).comp (hMq.pow_const 2)).integral_eq
    have hHlaw : (∫ z', (m - boundedDisorderObservable (X j z')) * q (X j z') ∂P) =
        ∫ u, (m - boundedDisorderObservable u) * q u ∂ν := ((hLaw j).comp hMh).integral_eq
    dsimp only [O, H]
    simp_rw [hQ, hXr]
    rw [hQlaw, hHlaw]
    exact hScalar A C hA hC hAC
  change c * (∫ z, (polymerMarginal hd μ γ (fun i => φ (X i z)) k x) ^ 2 ∂P) ≤
    ∫ z, (m - boundedDisorderObservable (X j z)) *
      polymerMarginal hd μ γ (fun i => φ (X i z)) k x ∂P
  rw [hEqO, hEqH, integral_prod _ hO, integral_prod _ hH, ← integral_const_mul]
  exact integral_mono (hO.integral_prod_left.const_mul c) hH.integral_prod_left hInner

theorem expected_auxiliary_overlap_response {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t : ℝ)
    {X : (ℕ × LatticeSite d) → α → ℝ} (hm : ∀ j, Measurable (X j))
    (hind : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν) (c m : ℝ)
    (hScalar : ∀ A C : ℝ, 0 ≤ A → 0 ≤ C → 0 < A + C →
      let Y := auxiliaryNormalizedWeight ν β t
      let q (u : ℝ) := A * Y u / (C + A * Y u)
      c * (∫ u, q u ^ 2 ∂ν) ≤ ∫ u, (m - boundedDisorderObservable u) * q u ∂ν) :
    let φ : ℝ → ℝ := fun u => β.val * u + t * boundedDisorderObservable u
    let μ := ν.map φ
    let γ : AdmissibleTemperature μ :=
      ⟨1, zero_lt_one, auxiliary_image_law_one_mem_integrableExpSet ν β t⟩
    c * (∫ z, fullPathOverlap hd μ γ (fun j => φ (X j z)) N hN ∂P) ≤
      m - (∫ z, auxiliaryPathSlope β.val t (fun j => X j z) N ∂P) / (N : ℝ) := by
  intro φ μ γ
  let q (k : Fin N) (x : LatticeSite d) (z : α) :=
    polymerMarginal hd μ γ (fun j => φ (X j z)) k x
  let H (k : Fin N) (x : LatticeSite d) (z : α) :=
    (m - boundedDisorderObservable (X (k.val, x) z)) * q k x z
  have hmZ (j) : Measurable (fun z => φ (X j z)) :=
    (continuous_auxiliary_site_energy β.val t).measurable.comp (hm j)
  have hiQ (k : Fin N) (x : LatticeSite d) : Integrable (fun z => q k x z ^ 2) P :=
    integrable_marginal_sq hd μ γ hmZ k x
  have hiH (k : Fin N) (x : LatticeSite d) : Integrable (H k x) P :=
    integrable_auxiliary_site_response hd ν β t hm k x m
  have hSumQ (k : Fin N) : (∫ z, (∑ x ∈ layerSites (d := d) k, q k x z ^ 2) ∂P) =
      ∑ x ∈ layerSites (d := d) k, ∫ z, q k x z ^ 2 ∂P := integral_finsetSum _ fun x _ => hiQ k x
  have hSumH (k : Fin N) : (∫ z, (∑ x ∈ layerSites (d := d) k, H k x z) ∂P) =
      ∑ x ∈ layerSites (d := d) k, ∫ z, H k x z ∂P := integral_finsetSum _ fun x _ => hiH k x
  have hPoint (z : α) : (∑ k : Fin N, ∑ x ∈ layerSites (d := d) k, H k x z) =
      (N : ℝ) * m - auxiliaryPathSlope β.val t (fun j => X j z) N := by
    simp only [H, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, q,
      layer_marginals_sum, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, auxiliaryPathSlope_eq_marginal_sum hd ν β t (fun j => X j z)]
    rfl
  have hSumHint : Integrable (fun z => ∑ k : Fin N, ∑ x ∈ layerSites (d := d) k, H k x z) P :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun x _ => hiH k x
  have hEInt : Integrable (fun z => auxiliaryPathSlope β.val t (fun j => X j z) N) P := by
    have h := (integrable_const ((N : ℝ) * m)).sub hSumHint
    change Integrable (fun z => (N : ℝ) * m - ∑ k : Fin N, ∑ x ∈ layerSites (d := d) k, H k x z) P at h
    simpa only [hPoint, sub_sub_cancel] using h
  have hn : 0 < (N : ℝ) := Nat.cast_pos.2 hN
  have hsite (k : Fin N) (x : LatticeSite d) :
      c * (∫ z, q k x z ^ 2 ∂P) ≤ ∫ z, H k x z ∂P :=
    expected_auxiliary_site_response hd ν β t hm hind hLaw k x c m hScalar
  calc
    c * (∫ z, fullPathOverlap hd μ γ (fun j => φ (X j z)) N hN ∂P) =
        (∑ k : Fin N, ∑ x ∈ layerSites (d := d) k, c * ∫ z, q k x z ^ 2 ∂P) / (N : ℝ) := by
      change c * (∫ z, ((∑ k : Fin N, ∑ x ∈ layerSites (d := d) k, q k x z ^ 2) / (N : ℝ)) ∂P) = _
      rw [integral_div, integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun x _ => hiQ k x)]
      simp_rw [hSumQ, ← Finset.mul_sum]
      exact (mul_div_assoc _ _ _).symm
    _ ≤ (∑ k : Fin N, ∑ x ∈ layerSites (d := d) k, ∫ z, H k x z ∂P) / (N : ℝ) :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x _ => hsite k x) hn.le
    _ = _ := by
      simp_rw [← hSumH]
      rw [← integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun x _ => hiH k x)]
      simp_rw [hPoint]
      rw [integral_sub (integrable_const _) hEInt, integral_const]
      simp only [probReal_univ, one_smul]
      field_simp

end
end LeanPractice.PathOverlap.Internal
