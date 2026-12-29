module

public import LeanPractice.PathOverlap.Internal.ObservableOverlap.OneSiteIntegration
public import LeanPractice.PathOverlap.Internal.ObservableOverlap.OneSiteParameters
public import LeanPractice.PathOverlap.Internal.ConditionalOverlapWeightedLower
public import LeanPractice.PathOverlap.Internal.IIDMeasurableVersions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Interval lower estimate for a general path observable

Adapts the existing BoundedObservableWeightedLower finite path/time argument.
Only the path observable is replaced by g; all Gibbs weights and conditional
overlap remain functions of the original disorder. The final source-data
consumer proves the scalar comparison, one-site representation and ordinary
integrability from the given law and weighted g hypothesis. The existing
measurable-version theorem transfers the result to the original AE iid field.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal.ObservableOverlap
public section

theorem integral_weighted_interval_observable_deficit_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ k, Measurable (X k))
    (hIndep : iIndepFun X P) (hLaw : ∀ k, IdentDistrib (X k) id P ν)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {a δ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    (g : ℝ → ℝ) (hg : Measurable g) (hgInt : Integrable g ν)
    (m ε K : ℝ) (hK : 0 ≤ K)
    (hscalar : ∀ α ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      (∫ x, oneVariableWeight a α c (Real.exp ((β : ℝ) * x)) * (m - g x) ∂ν) ≤
        ε * (∫ x, oneVariableWeight a α c (Real.exp ((β : ℝ) * x)) ∂ν) +
        K * (∫ x, oneVariableWeight a α c (Real.exp ((β : ℝ) * x)) *
          oneVariableVisit α (Real.exp ((β : ℝ) * x)) ∂ν)) :
    (∫ z, ∑ s : WalkSteps d N,
      weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
        (m - pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s) ∂P) ≤
      ε * (∫ z, ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s ∂P) + K := by
  let T := WalkSteps d N
  let κ := ↥(Finset.Icc i j)
  let L : ℝ := (Finset.Icc i j).card
  let hk (k : κ) : 1 ≤ k.val ∧ k.val ≤ N :=
    ⟨hi.trans (Finset.mem_Icc.mp k.property).1, (Finset.mem_Icc.mp k.property).2.trans hj⟩
  let site (s : T) (k : κ) : ℕ+ × LatticeSite d :=
    (⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (hk k).1⟩, walkPositionAt hd s k.val (hk k).2)
  let f (s : T) (η : ℕ+ × LatticeSite d → ℝ) :=
    weightedPathProbability hd β η i j hi hij hj a δ s
  let q (s : T) (k : κ) (η : ℕ+ × LatticeSite d → ℝ) :=
    polymerVisitProbability hd β η k.val (hk k) (walkPositionAt hd s k.val (hk k).2)
  have hL : 0 < L := interval_card_pos hi hij hj
  have hcard : (Fintype.card κ : ℝ) = L := by simp only [κ, L, Fintype.card_coe]
  have hX (k : ℕ+ × LatticeSite d) : Integrable (fun z => g (X k z)) P :=
    ((hLaw k).comp hg).integrable_iff.mpr hgInt
  have hfield : Measurable (fun z k => X k z) := Measurable.of_eval hm
  have hf (s : T) : Measurable (f s) := measurable_weightedPathProbability hd β i j hi hij hj a δ s
  have hq (s : T) (k : κ) : Measurable (q s k) :=
    measurable_polymerVisitProbability hd β (fun k => measurable_pi_apply k) _ _ _
  have hfb (s : T) (η : ℕ+ × LatticeSite d → ℝ) : 0 ≤ f s η ∧ f s η ≤ δ ^ (-a) :=
    weightedPathProbability_nonneg_le hd β η i j hi hij hj ha.1.le hδ s
  have hqb (s : T) (k : κ) (η : ℕ+ × LatticeSite d → ℝ) :
      0 ≤ q s k η ∧ q s k η ≤ 1 :=
    ⟨polymerVisitProbability_nonneg hd β η _ _ _, polymerVisitProbability_le_one hd β η _ _ _⟩
  have hiF (s : T) : Integrable (fun z => f s (fun k => X k z)) P :=
    integrable_weightedPathProbability P hd β X (fun k => (hm k).aemeasurable)
      i j hi hij hj ha.1.le hδ s
  have hiD (k : κ) (s : T) :
      Integrable (fun z => f s (fun k => X k z) * (m - g (X (site s k) z))) P :=
    integrable_weightedPathProbability_mul P hd β X (fun k => (hm k).aemeasurable)
      i j hi hij hj ha.1.le hδ s ((integrable_const m).sub (hX _))
  have hiQ (k : κ) (s : T) : Integrable
      (fun z => f s (fun k => X k z) * q s k (fun k => X k z)) P :=
    (hiF s).mul_bdd (c := 1) ((hq s k).comp hfield).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hqb s k _).1]; exact (hqb s k _).2)
  have hsite (k : κ) (s : T) :
      (∫ z, f s (fun k => X k z) * (m - g (X (site s k) z)) ∂P) ≤
        ε * (∫ z, f s (fun k => X k z) ∂P) +
        K * (∫ z, f s (fun k => X k z) * q s k (fun k => X k z) ∂P) := by
    apply integral_weighted_one_site_observable_deficit_le ν P X hm hIndep hLaw
      g hg hgInt (site s k) (β : ℝ) a m ε K (f s) (q s k) (hf s) (hq s k)
      (δ ^ (-a)) (hfb s) (hqb s k)
    · intro η
      obtain ⟨C, hC, α, hα, c, hc, hrep⟩ :=
        weightedPathProbability_one_site_formula hd β η i j hi hij hj a hδ s k.val (hk k)
      exact ⟨C, hC.le, α, hα, c, hc, hrep⟩
    · exact hscalar
  have hdeficit (z : Ω) :
      (∑ s : T, f s (fun k => X k z) *
        (m - pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s)) =
      (∑ k : κ, ∑ s : T, f s (fun k => X k z) * (m - g (X (site s k) z))) / L := by
    simpa only [pathIntervalDisorderAverage, site, hk, κ, L, Fintype.card_coe] using
      finite_average_deficit (fun s => f s (fun k => X k z))
        (fun k s => g (X (site s k) z)) m (show (Fintype.card κ : ℝ) ≠ 0 by
          simpa only [κ, L, Fintype.card_coe] using hL.ne')
  have hQpoint (z : Ω) :
      (∑ k : κ, ∑ s : T, f s (fun k => X k z) * q s k (fun k => X k z)) / L ≤ 1 := by
    have heq : (∑ k : κ, ∑ s : T, f s (fun k => X k z) * q s k (fun k => X k z)) / L =
        ∑ s : T, f s (fun k => X k z) *
          conditionalOverlap hd β (fun k => X k z) i j hi hij hj s := by
      unfold conditionalOverlap
      simp_rw [← mul_div_assoc, Finset.mul_sum]
      rw [← Finset.sum_div, Finset.sum_comm]
    rw [heq]
    exact weighted_conditionalOverlap_sum_le_one hd β (fun k => X k z) i j hi hij hj
      ⟨ha.1.le, ha.2.le⟩ hδ
  have hQint := (integrable_finsetSum Finset.univ (fun k _ =>
    integrable_finsetSum Finset.univ (fun s _ => hiQ k s))).div_const L
  have hQbound := integral_mono hQint (integrable_const (1 : ℝ)) hQpoint
  rw [integral_div, integral_finsetSum _ (fun k _ =>
    integrable_finsetSum Finset.univ (fun s _ => hiQ k s))] at hQbound
  simp only [integral_const, probReal_univ, one_smul] at hQbound
  simp_rw [integral_finsetSum Finset.univ (fun s _ => hiQ _ s)] at hQbound
  have hdeficitInt :
      (∫ z, ∑ s : T, f s (fun k => X k z) *
        (m - pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s) ∂P) =
      (∑ k : κ, ∑ s : T, ∫ z, f s (fun k => X k z) * (m - g (X (site s k) z)) ∂P) / L := by
    simp_rw [hdeficit]
    rw [integral_div, integral_finsetSum _ (fun k _ =>
      integrable_finsetSum Finset.univ (fun s _ => hiD k s))]
    simp_rw [integral_finsetSum Finset.univ (fun s _ => hiD _ s)]
  rw [hdeficitInt]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    Finset.sum_le_sum (s := Finset.univ) fun s _ => hsite k s
  have havg := div_le_div_of_nonneg_right hsum hL.le
  have hright :
      (∑ k : κ, ∑ s : T, (ε * (∫ z, f s (fun k => X k z) ∂P) +
        K * (∫ z, f s (fun k => X k z) * q s k (fun k => X k z) ∂P))) / L =
      ε * (∫ z, ∑ s : T, f s (fun k => X k z) ∂P) +
        K * ((∑ k : κ, ∑ s : T,
          ∫ z, f s (fun k => X k z) * q s k (fun k => X k z) ∂P) / L) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_const, integral_finsetSum _ (fun s _ => hiF s)]
    simp only [Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp
  rw [hright] at havg
  exact havg.trans (add_le_add le_rfl (mul_le_of_le_one_right hK hQbound))


theorem exists_observable_interval_lower_parameters
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0) (hβ : 0 < (β : ℝ))
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hInt : Integrable (fun x : ℝ =>
      (1 + normalizedDisorderWeight ν β hExp x) * |g x|) ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {d N : ℕ} (hd : 0 < d) (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
        (_hIndep : iIndepFun X P) (_hLaw : ∀ k, IdentDistrib (X k) id P ν)
        (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
        (δ : ℝ) (_hδ : 0 < δ),
        Integrable (fun z => ∑ s : WalkSteps d N,
          weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
            ((∫ x, normalizedDisorderWeight ν β hExp x * g x ∂ν) -
              pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s)) P ∧
        (∫ z, ∑ s : WalkSteps d N,
          weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
            ((∫ x, normalizedDisorderWeight ν β hExp x * g x ∂ν) -
              pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s) ∂P) ≤
          ε * (∫ z, ∑ s : WalkSteps d N,
            weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s ∂P) + K := by
  obtain ⟨a, ha, K, hK, hscalar⟩ :=
    exists_observable_overlap_parameters ν β hβ hExp g hg hInt hε
  have hgInt := integrable_observable_of_normalized_weighted_integrable ν β hExp g hg hInt
  refine ⟨a, ha, K, hK, ?_⟩
  intro Ω instΩ P instP d N hd X hIndep hLaw i j hi hij hj δ hδ
  let m : ℝ := ∫ x, normalizedDisorderWeight ν β hExp x * g x ∂ν
  have hXg (k : ℕ+ × LatticeSite d) : Integrable (fun z => g (X k z)) P :=
    ((hLaw k).comp hg).integrable_iff.mpr hgInt
  have hiD : Integrable (fun z => ∑ s : WalkSteps d N,
      weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
        (m - pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s)) P :=
    integrable_finsetSum Finset.univ (fun s _ =>
      integrable_weightedPathProbability_mul P hd β X (fun k => (hLaw k).aemeasurable_fst)
        i j hi hij hj ha.1.le hδ s
        ((integrable_const m).sub (integrable_pathIntervalDisorderAverage hd P
          (fun k z => g (X k z)) hXg i j hi hij hj s)))
  refine ⟨hiD, ?_⟩
  obtain ⟨X', hm', hi', hl', hae⟩ := exists_measurable_iid_versions P ν X hIndep hLaw
  have hD :
      (∫ z, ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
          (m - pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s) ∂P) =
      (∫ z, ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X' k z) i j hi hij hj a δ s *
          (m - pathIntervalDisorderAverage hd (fun k => g (X' k z)) i j hi hij hj s) ∂P) := by
    apply integral_congr_ae
    exact hae.mono fun z hz => by
      have hobs : (fun k => g (X k z)) = (fun k => g (X' k z)) :=
        funext fun k => congrArg g (congrFun hz k)
      dsimp only
      rw [hz, hobs]
  have hM :
      (∫ z, ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s ∂P) =
      (∫ z, ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X' k z) i j hi hij hj a δ s ∂P) := by
    apply integral_congr_ae
    exact hae.mono fun _ hz => by
      dsimp only
      rw [hz]
  change (∫ z, ∑ s : WalkSteps d N,
      weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
        (m - pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s) ∂P) ≤
    ε * (∫ z, ∑ s : WalkSteps d N,
      weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s ∂P) + K
  rw [hD, hM]
  exact integral_weighted_interval_observable_deficit_le ν P hd β X' hm' hi' hl'
    i j hi hij hj ha hδ g hg hgInt m ε K hK hscalar

end
end LeanPractice.PathOverlap.Internal.ObservableOverlap
