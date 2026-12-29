module

public import LeanPractice.PathOverlap.Internal.ObservableOverlap.Upper
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-interval suprema and the polynomial overlap bound

Adapts the finite-family and limsup argument in BoundedObservablePolynomialLimit.
The positive-part convergence is exactly the source hypothesis for the general
g observable. The interval lower estimate is a structural input supplied by the
completed lower chain in Main. Finiteness/nonemptiness of the suprema and all
integrability are proved; no free-energy or temperature-interiority result enters.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
namespace LeanPractice.PathOverlap.Internal.ObservableOverlap
public section

theorem conditional_overlap_polynomial_bound_of_observable_lower
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hX : ∀ k, AEMeasurable (X k) P)
    (g : ℝ → ℝ) (hGint : ∀ k, Integrable (fun z => g (X k z)) P)
    (m κ : ℝ) (hκ : 0 < κ) {a K : ℝ} (ha : 0 ≤ a)
    (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1) (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hlower : ∀ (N : ℕ+) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
      (∫ z, ∑ s : WalkSteps d N.val,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
          (m - pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s) ∂P) ≤
        (κ / 2) * (∫ z, ∑ s : WalkSteps d N.val,
          weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s ∂P) + K)
    (hE : Tendsto
      (fun N : ℕ+ => sSup {q : ℝ |
        ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
          η * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧
          q = ∫ z, ∑ s : WalkSteps d N.val,
            polymerPathProbability hd β (fun k => X k z) N.val s *
              max (pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s - m + κ) 0 ∂P})
      atTop (𝓝 (0 : ℝ))) :
    limsup (fun N : ℕ+ => sSup {q : ℝ |
      ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
        η * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧
        q = ∫ z, smallConditionalOverlapMass hd β (fun k => X k z)
          i j hi hij hj δ ∂P})
      atTop ≤ ((4 / (2 * κ)) * 2 ^ a * K) * δ ^ a := by
  let G : ℝ := 2 * κ
  have hG : 0 < G := mul_pos (by norm_num) hκ
  let C := (4 / G) * 2 ^ a * K
  let B := (4 / G) * 2 ^ a
  let p (N : ℕ+) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val) :=
    ∫ z, smallConditionalOverlapMass hd β (fun k => X k z) i j hi hij hj δ ∂P
  let e (N : ℕ+) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val) :=
    ∫ z, ∑ s : WalkSteps d N.val, polymerPathProbability hd β (fun k => X k z) N.val s *
      max (pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s - m + κ) 0 ∂P
  let pS (N : ℕ+) := sSup {q : ℝ |
    ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
      η * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧ q = p N i j hi hij hj}
  let eS (N : ℕ+) := sSup {q : ℝ |
    ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
      η * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧ q = e N i j hi hij hj}
  have hEactual : Tendsto eS atTop (𝓝 (0 : ℝ)) := hE
  have hB : 0 ≤ B := mul_nonneg (div_pos (by norm_num) hG).le
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hiP (N : ℕ+) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val) :
      Integrable (fun z => smallConditionalOverlapMass hd β (fun k => X k z)
        i j hi hij hj δ) P := by
    refine (integrable_const (1 : ℝ)).mono'
      ((measurable_smallConditionalOverlapMass hd β i j hi hij hj δ).comp_aemeasurable
        (aemeasurable_pi_iff.2 hX)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (smallConditionalOverlapMass_bounds hd β _ i j hi hij hj δ).1]
      exact (smallConditionalOverlapMass_bounds hd β _ i j hi hij hj δ).2
  have hp0 (N : ℕ+) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val) :
      0 ≤ p N i j hi hij hj :=
    integral_nonneg fun z => (smallConditionalOverlapMass_bounds hd β _ i j hi hij hj δ).1
  have hbound (N : ℕ+) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val) :
      p N i j hi hij hj ≤ C * δ ^ a + B * e N i j hi hij hj := by
    let W := ∫ z, ∑ s : WalkSteps d N.val,
      weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s ∂P
    let T := ∫ z, ∑ s : WalkSteps d N.val,
      weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
        pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s ∂P
    have hD := hlower N i j hi hij hj
    rw [integral_weighted_observable_deficit_eq P hd β X hX g hGint
      i j hi hij hj ha hδ.1 m] at hD
    have heps : G / 4 = κ / 2 := by dsimp only [G]; ring
    rw [← heps] at hD
    have hUraw := integral_weighted_interval_observable_upper P hd β X hX g hGint
      i j hi hij hj ha hδ.1 (m - G / 2)
    have hshift (x : ℝ) : x - (m - G / 2) = x - m + κ := by
      dsimp only [G]
      ring
    have hU : T ≤ (m - G / 2) * W + δ ^ (-a) * e N i j hi hij hj := by
      simpa only [hshift] using hUraw
    have hiW := integrable_finsetSum Finset.univ (fun s _ =>
      integrable_weightedPathProbability P hd β X hX
        i j hi hij hj ha hδ.1 s)
    have hP := integral_mono (hiP N i j hi hij hj) (hiW.const_mul ((2 * δ) ^ a))
      (fun z => smallConditionalOverlapMass_le_weight hd β (fun k => X k z)
        i j hi hij hj ha hδ.1)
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
      (tendsto_const_nhds (x := C * δ ^ a)).add ((tendsto_const_nhds (x := B)).mul hEactual)
  change limsup pS atTop ≤ C * δ ^ a
  exact (limsup_le_limsup (Eventually.of_forall hsupbound)
    (isCoboundedUnder_le_of_le atTop hpS0) hR.isBoundedUnder_le).trans_eq hR.limsup_eq


end
end LeanPractice.PathOverlap.Internal.ObservableOverlap
