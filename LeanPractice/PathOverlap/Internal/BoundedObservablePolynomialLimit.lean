module

public import Drafts.PathOverlap.Frozen.AuxiliaryPathObservable
public import LeanPractice.PathOverlap.Internal.BoundedObservableWeightedLower
public import LeanPractice.PathOverlap.Internal.BoundedObservableWeightedComparison
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-! Polynomial conditional-overlap control from a bounded-observable gap and the actual path bound. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem bounded_observable_conditional_overlap_polynomial_bound_of_measurable
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun x : ℝ => Real.exp (t * |x|)) ν)
    (d : ℕ) (hd : 0 < d) (β : AdmissibleTemperature ν)
    (r : ℝ)
    (hr : Tendsto (fun t : ℝ =>
      (auxiliaryFreeEnergy hd ν hmean hsecond hexp β t -
        auxiliaryFreeEnergy hd ν hmean hsecond hexp β 0) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 r))
    {a K G : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hK : 0 ≤ K) (hG : 0 < G)
    (hgap : deriv (auxiliaryAnnealedFreeEnergy ν β) 0 -
      r = G)
    (hscalar : ∀ α ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      (∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) *
        (deriv (auxiliaryAnnealedFreeEnergy ν β) 0 - boundedDisorderObservable x) ∂ν) ≤
        (G / 4) * (∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) ∂ν) +
        K * (∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) *
          oneVariableVisit α (Real.exp (β.val * x)) ∂ν))
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ k, Measurable (X k))
    (hIndep : iIndepFun X P) (hLaw : ∀ k, IdentDistrib (X k) id P ν)
    (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1) (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    let b0 : ℝ≥0 := ⟨β.val, le_of_lt β.property.1⟩
    limsup (fun N : ℕ+ => sSup {q : ℝ |
      ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
        η * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧
        q = ∫ z, smallConditionalOverlapMass hd b0 (fun k => X k z) i j hi hij hj δ ∂P})
      atTop ≤ ((4 / G) * 2 ^ a * K) * δ ^ a := by
  intro b0
  let m := deriv (auxiliaryAnnealedFreeEnergy ν β) 0
  let C := (4 / G) * 2 ^ a * K
  let B := (4 / G) * 2 ^ a
  let p (N : ℕ+) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val) :=
    ∫ z, smallConditionalOverlapMass hd b0 (fun k => X k z) i j hi hij hj δ ∂P
  let e (N : ℕ+) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val) :=
    ∫ z, ∑ s : WalkSteps d N.val, polymerPathProbability hd b0 (fun k => X k z) N.val s *
      max (pathIntervalDisorderAverage hd (fun k => boundedDisorderObservable (X k z)) i j hi hij hj s - (m - G / 2)) 0 ∂P
  let pS (N : ℕ+) := sSup {q : ℝ |
    ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
      η * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧ q = p N i j hi hij hj}
  let eS (N : ℕ+) := sSup {q : ℝ |
    ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
      η * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧ q = e N i j hi hij hj}
  have hcenter : r + G / 2 =
      deriv (auxiliaryAnnealedFreeEnergy ν β) 0 - G / 2 := by linarith only [hgap]
  obtain ⟨r', hr', _⟩ := LeanPractice.PathOverlap.auxiliary_path_interval_observable_upper
    ν hmean hsecond hexp d hd Ω P X hIndep hLaw β
  have hrr : r' = r := tendsto_nhds_unique hr'.1 hr
  have hE0 := (hr'.2 η (G / 2) hη (half_pos hG)).2
  rw [hrr] at hE0
  have hE : Tendsto eS atTop (𝓝 (0 : ℝ)) := by
    simpa only [eS, e, m, b0, sub_sub, hcenter] using hE0
  have hB : 0 ≤ B := mul_nonneg (div_pos (by norm_num) hG).le
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hiP (N : ℕ+) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val) :
      Integrable (fun z => smallConditionalOverlapMass hd b0 (fun k => X k z)
        i j hi hij hj δ) P := by
    refine (integrable_const (1 : ℝ)).mono'
      ((measurable_smallConditionalOverlapMass hd b0 i j hi hij hj δ).comp
        (Measurable.of_eval hm)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (smallConditionalOverlapMass_bounds hd b0 _ i j hi hij hj δ).1]
      exact (smallConditionalOverlapMass_bounds hd b0 _ i j hi hij hj δ).2
  have hp0 (N : ℕ+) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val) :
      0 ≤ p N i j hi hij hj :=
    integral_nonneg fun z => (smallConditionalOverlapMass_bounds hd b0 _ i j hi hij hj δ).1
  have hbound (N : ℕ+) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val) :
      p N i j hi hij hj ≤ C * δ ^ a + B * e N i j hi hij hj := by
    let W := ∫ z, ∑ s : WalkSteps d N.val,
      weightedPathProbability hd b0 (fun k => X k z) i j hi hij hj a δ s ∂P
    let T := ∫ z, ∑ s : WalkSteps d N.val,
      weightedPathProbability hd b0 (fun k => X k z) i j hi hij hj a δ s *
        pathIntervalDisorderAverage hd (fun k => boundedDisorderObservable (X k z)) i j hi hij hj s ∂P
    have hD := integral_weighted_interval_bounded_observable_deficit_le ν P hd b0 X hm hIndep hLaw
      i j hi hij hj ha hδ.1 m (G / 4) K hK hscalar
    rw [integral_weighted_bounded_observable_deficit_eq P hd b0 X (fun k => (hm k).aemeasurable) i j hi hij hj ha.1.le hδ.1 m] at hD
    have hU := integral_weighted_interval_bounded_observable_upper P hd b0 X (fun k => (hm k).aemeasurable)
      i j hi hij hj ha.1.le hδ.1 (m - G / 2)
    have hiW := integrable_finsetSum Finset.univ (fun s _ =>
      integrable_weightedPathProbability P hd b0 X (fun k => (hm k).aemeasurable)
        i j hi hij hj ha.1.le hδ.1 s)
    have hP := integral_mono (hiP N i j hi hij hj) (hiW.const_mul ((2 * δ) ^ a))
      (fun z => smallConditionalOverlapMass_le_weight hd b0 (fun k => X k z)
        i j hi hij hj ha.1.le hδ.1)
    rw [integral_const_mul] at hP
    exact conditional_overlap_weighted_comparison hG hδ.1 hD hU hP
  have hsupbound (N : ℕ+) : pS N ≤ C * δ ^ a + B * eS N := by
    apply csSup_le (interval_value_family_nonempty N η hη.2 (p N))
    rintro q ⟨i, j, hi, hij, hj, hlength, rfl⟩
    have he : e N i j hi hij hj ≤ eS N :=
      le_csSup (finite_interval_value_family N.val η (e N)).bddAbove
        ⟨i, j, hi, hij, hj, hlength, rfl⟩
    exact (hbound N i j hi hij hj).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hB))
  have hpS0 (N : ℕ+) : 0 ≤ pS N := by
    obtain ⟨q, hq⟩ := interval_value_family_nonempty N η hη.2 (p N)
    have hq0 : 0 ≤ q := by
      rcases hq with ⟨i, j, hi, hij, hj, _, rfl⟩
      exact hp0 N i j hi hij hj
    exact hq0.trans (le_csSup (finite_interval_value_family N.val η (p N)).bddAbove hq)
  have hR : Tendsto (fun N => C * δ ^ a + B * eS N) atTop (𝓝 (C * δ ^ a)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := C * δ ^ a)).add ((tendsto_const_nhds (x := B)).mul hE)
  change limsup pS atTop ≤ C * δ ^ a
  exact (limsup_le_limsup (Eventually.of_forall hsupbound)
    (isCoboundedUnder_le_of_le atTop hpS0) hR.isBoundedUnder_le).trans_eq hR.limsup_eq

end
end LeanPractice.PathOverlap.Internal
