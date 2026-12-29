module

public import LeanPractice.PathOverlap.Internal.InfiniteExponentialTilt
public import LeanPractice.PathOverlap.Internal.IidEnvironment
public import LeanPractice.PathOverlap.Internal.IidFreeEnergy
import Mathlib.MeasureTheory.Integral.Prod

/-! Independent one-coordinate resampling and the sampled-path estimate. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal
@[expose] public section
universe u

theorem integrable_of_zero_le_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hm : AEMeasurable f P) (hb : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : Integrable f P := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
  exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hb z).1]; exact (hb z).2

theorem integral_one_site_restriction_le {J Ω : Type*} [DecidableEq J] [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : J → Ω → ℝ) (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hl : ∀ j, IdentDistrib (X j) id P ν) (β : ℝ≥0) (K : ℝ)
    (j : J) (q : (J → ℝ) → ℝ) (hq : Measurable q)
    (hb : ∀ η, 0 ≤ q η ∧ q η ≤ 1)
    (hrep : ∀ (η : J → ℝ) (y : ℝ), q (Function.update η j y) =
      siteTilt (q (Function.update η j 0)) (Real.exp ((β : ℝ) * y)))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (∫ z, if X j z ≤ K ∧ q (fun l => X l z) ≤ u then q (fun l => X l z) else 0 ∂P) ≤
      (2 * max (Real.exp ((β : ℝ) * K)) 1 / (∫ x, regularizedExponential β u x ∂ν)) *
        ∫ z, q (fun l => X l z) ∂P := by
  let F (η : J → ℝ) := if η j ≤ K ∧ q η ≤ u then q η else 0
  have hF : Measurable F := hq.ite
    ((measurableSet_le (measurable_pi_apply j) measurable_const).inter
      (measurableSet_le hq measurable_const)) measurable_const
  have hFb (η : J → ℝ) : 0 ≤ F η ∧ F η ≤ 1 := by
    dsimp [F]; split_ifs
    · exact hb η
    · exact ⟨le_rfl, zero_le_one⟩
  let R (w : Ω × Ω) (l : J) := refresh ({j} : Set J) X l w
  have hR : Measurable R := Measurable.of_eval (measurable_refresh _ hm)
  have hiF := integrable_of_zero_le_le_one (P := P.prod P) (hF.comp hR).aemeasurable (fun w => hFb (R w))
  have hiq := integrable_of_zero_le_le_one (P := P.prod P) (hq.comp hR).aemeasurable (fun w => hb (R w))
  change Integrable (fun w => F (R w)) (P.prod P) at hiF
  change Integrable (fun w => q (R w)) (P.prod P) at hiq
  have hdist := identDistrib_refresh ({j} : Set J) hm hi
  have heqF := (hdist.comp hF).integral_eq
  have heqq := (hdist.comp hq).integral_eq
  change (∫ z, F (fun l => X l z) ∂P) = ∫ w, F (R w) ∂P.prod P at heqF
  change (∫ z, q (fun l => X l z) ∂P) = ∫ w, q (R w) ∂P.prod P at heqq
  change (∫ z, F (fun l => X l z) ∂P) ≤ _
  rw [heqF, heqq, integral_prod _ hiF, integral_prod _ hiq, ← integral_const_mul]
  apply integral_mono hiF.integral_prod_left (hiq.integral_prod_left.const_mul _)
  intro z
  let η : J → ℝ := fun l => X l z
  let α := q (Function.update η j 0)
  have hr (z' : Ω) : R (z, z') = Function.update η j (X j z') := by
    funext l
    by_cases h : l = j
    · subst l
      simp only [R, refresh, Set.mem_singleton_iff, ite_eq_left rfl, Function.update_self]
    · simp only [R, refresh, Set.mem_singleton_iff, ite_eq_right h, Function.update_of_ne h, η]
  have hqr (z' : Ω) : q (R (z, z')) = siteTilt α (Real.exp ((β : ℝ) * X j z')) := by
    rw [hr, hrep]
  have hFr (z' : Ω) : F (R (z, z')) =
      if X j z' ≤ K ∧ siteTilt α (Real.exp ((β : ℝ) * X j z')) ≤ u
      then siteTilt α (Real.exp ((β : ℝ) * X j z')) else 0 := by
    dsimp [F]
    rw [hqr, hr, Function.update_self]
  simp_rw [hFr, hqr]
  have hα := hb (Function.update η j 0)
  have hqs := measurable_siteTilt_exp β α
  have hFs : Measurable (fun x : ℝ => if x ≤ K ∧ siteTilt α (Real.exp ((β : ℝ) * x)) ≤ u
      then siteTilt α (Real.exp ((β : ℝ) * x)) else 0) :=
    hqs.ite ((measurableSet_le measurable_id measurable_const).inter
      (measurableSet_le hqs measurable_const)) measurable_const
  have heF := ((hl j).comp hFs).integral_eq
  have heq := ((hl j).comp hqs).integral_eq
  change (∫ z', (if X j z' ≤ K ∧ siteTilt α (Real.exp ((β : ℝ) * X j z')) ≤ u
      then siteTilt α (Real.exp ((β : ℝ) * X j z')) else 0) ∂P) = _ at heF
  change (∫ z', siteTilt α (Real.exp ((β : ℝ) * X j z')) ∂P) = _ at heq
  rw [heF, heq]
  exact integral_siteTilt_restricted_le ν β K hα hu

noncomputable def sampledSmallVisitMass {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (K u : ℝ) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) : ℝ :=
  ∑ s : WalkSteps d N,
    if η ((⟨k, Nat.lt_of_lt_of_le Nat.zero_lt_one hk.1⟩ : ℕ+), walkPositionAt hd s k hk.2) ≤ K ∧
        polymerVisitProbability hd β η k hk (walkPositionAt hd s k hk.2) ≤ u
    then polymerPathProbability hd β η N s else 0

theorem sampledSmallVisitMass_nonneg_le_one {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (K u : ℝ) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) :
    0 ≤ sampledSmallVisitMass hd β η K u k hk ∧ sampledSmallVisitMass hd β η K u k hk ≤ 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro s _
    split_ifs
    · exact (polymerPathProbability_pos hd β η s).le
    · rfl
  · rw [← sum_polymerPathProbability hd β η N]
    apply Finset.sum_le_sum
    intro s _
    split_ifs
    · rfl
    · exact (polymerPathProbability_pos hd β η s).le

theorem measurable_sampledSmallVisitMass {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (K u : ℝ) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) :
    Measurable (fun η : ℕ+ × LatticeSite d → ℝ => sampledSmallVisitMass hd β η K u k hk) := by
  apply Finset.measurable_sum
  intro s _
  exact (measurable_polymerPathProbability hd β (fun j => measurable_pi_apply j) s).ite
    ((measurableSet_le (measurable_pi_apply _) measurable_const).inter
      (measurableSet_le (measurable_polymerVisitProbability hd β (fun j => measurable_pi_apply j) k hk _)
        measurable_const)) measurable_const

theorem integrable_sampledSmallVisitMass {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    {X : (ℕ+ × LatticeSite d) → Ω → ℝ} (hm : ∀ j, AEMeasurable (X j) P)
    (K u : ℝ) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) :
    Integrable (fun z => sampledSmallVisitMass hd β (fun j => X j z) K u k hk) P :=
  integrable_of_zero_le_le_one
    ((measurable_sampledSmallVisitMass hd β K u k hk).comp_aemeasurable (aemeasurable_pi_iff.2 hm))
    (fun z => sampledSmallVisitMass_nonneg_le_one hd β (fun j => X j z) K u k hk)

theorem integral_sampledSmallVisitMass_le_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P) (hl : ∀ j, IdentDistrib (X j) id P ν)
    (β : ℝ≥0) (K : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) :
    (∫ z, sampledSmallVisitMass hd β (fun j => X j z) K u k hk ∂P) ≤
      2 * max (Real.exp ((β : ℝ) * K)) 1 / (∫ x, regularizedExponential β u x ∂ν) := by
  let kp : ℕ+ := ⟨k, Nat.lt_of_lt_of_le Nat.zero_lt_one hk.1⟩
  let T := Finset.univ.image (fun s : WalkSteps d N => walkPositionAt hd s k hk.2)
  let q (x : LatticeSite d) (η : ℕ+ × LatticeSite d → ℝ) := polymerVisitProbability hd β η k hk x
  let F (x : LatticeSite d) (η : ℕ+ × LatticeSite d → ℝ) :=
    if η (kp, x) ≤ K ∧ q x η ≤ u then q x η else 0
  have hF (x : LatticeSite d) : Measurable (F x) :=
    (measurable_polymerVisitProbability hd β (fun j => measurable_pi_apply j) k hk x).ite
      ((measurableSet_le (measurable_pi_apply _) measurable_const).inter
        (measurableSet_le (measurable_polymerVisitProbability hd β (fun j => measurable_pi_apply j) k hk x)
          measurable_const)) measurable_const
  have hFb (x : LatticeSite d) (η : ℕ+ × LatticeSite d → ℝ) : 0 ≤ F x η ∧ F x η ≤ 1 := by
    dsimp [F]; split_ifs
    · exact ⟨polymerVisitProbability_nonneg hd β η k hk x, polymerVisitProbability_le_one hd β η k hk x⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hgroup (η : ℕ+ × LatticeSite d → ℝ) : sampledSmallVisitMass hd β η K u k hk =
      ∑ x ∈ T, F x η := by
    have h := sum_polymerVisitProbability_mul hd β η k hk
      (fun x => if η (kp, x) ≤ K ∧ q x η ≤ u then 1 else 0)
    have hf (x : LatticeSite d) : q x η *
        (if η (kp, x) ≤ K ∧ q x η ≤ u then 1 else 0) = F x η := by
      dsimp [F]; split_ifs <;> simp only [mul_one, mul_zero]
    have hs (s : WalkSteps d N) : polymerPathProbability hd β η N s *
        (if η (kp, walkPositionAt hd s k hk.2) ≤ K ∧ q (walkPositionAt hd s k hk.2) η ≤ u then 1 else 0) =
        if η (kp, walkPositionAt hd s k hk.2) ≤ K ∧ q (walkPositionAt hd s k hk.2) η ≤ u
        then polymerPathProbability hd β η N s else 0 := by split_ifs <;> simp only [mul_one, mul_zero]
    change (∑ x ∈ T, q x η * _) = _ at h
    simp_rw [hf, hs] at h
    exact h.symm
  simp_rw [hgroup]
  have hiF (x : LatticeSite d) : Integrable (fun z => F x (fun j => X j z)) P :=
    integrable_of_zero_le_le_one ((hF x).comp (Measurable.of_eval hm)).aemeasurable
      (fun z => hFb x (fun j => X j z))
  rw [integral_finsetSum T (fun x _ => hiF x)]
  let C := 2 * max (Real.exp ((β : ℝ) * K)) 1 / (∫ x, regularizedExponential β u x ∂ν)
  calc
    _ ≤ ∑ x ∈ T, C * ∫ z, q x (fun j => X j z) ∂P := by
      apply Finset.sum_le_sum
      intro x _
      apply integral_one_site_restriction_le ν P X hm hi hl β K (kp, x) (q x)
        (measurable_polymerVisitProbability hd β (fun j => measurable_pi_apply j) k hk x)
        (fun η => ⟨polymerVisitProbability_nonneg hd β η k hk x, polymerVisitProbability_le_one hd β η k hk x⟩)
      intro η y
      simpa only [q, kp, siteTilt] using polymerVisitProbability_update_site hd β η k hk x y
      exact hu
    _ = C := by
      rw [← Finset.mul_sum, ← integral_finsetSum T (fun x _ => integrable_of_zero_le_le_one
        ((measurable_polymerVisitProbability hd β hm k hk x).aemeasurable)
        (fun z => ⟨polymerVisitProbability_nonneg hd β _ k hk x, polymerVisitProbability_le_one hd β _ k hk x⟩))]
      have hs (z : Ω) : (∑ x ∈ T, q x (fun j => X j z)) = 1 := sum_polymerVisitProbability hd β _ k hk
      change C * (∫ z, (∑ x ∈ T, q x (fun j => X j z)) ∂P) = C
      rw [show (fun z => ∑ x ∈ T, q x (fun j => X j z)) = (fun _ => (1 : ℝ)) from funext hs]
      rw [integral_const, probReal_univ, one_smul, mul_one]

theorem integral_sampledSmallVisitMass_le {Ω : Type u} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun X P) (hl : ∀ j, IdentDistrib (X j) id P ν)
    (β : ℝ≥0) (K : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) :
    (∫ z, sampledSmallVisitMass hd β (fun j => X j z) K u k hk ∂P) ≤
      2 * max (Real.exp ((β : ℝ) * K)) 1 / (∫ x, regularizedExponential β u x ∂ν) := by
  let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let Y (j : ℕ+ × LatticeSite d) (η : ℕ+ × LatticeSite d → ℝ) := η j
  have h := identDistrib_iid_common_law ν P Q X Y hi (canonical_disorder_iIndepFun d ν) hl
    (canonical_disorder_identDistrib d ν)
  have heq := (h.comp (measurable_sampledSmallVisitMass hd β K u k hk)).integral_eq
  change (∫ z, sampledSmallVisitMass hd β (fun j => X j z) K u k hk ∂P) = _ at heq
  rw [heq]
  exact integral_sampledSmallVisitMass_le_of_measurable hd ν Q Y
    (fun j => measurable_pi_apply j) (canonical_disorder_iIndepFun d ν)
    (canonical_disorder_identDistrib d ν) β K hu k hk

end
end LeanPractice.PathOverlap.Internal
