module

public import LeanPractice.PathOverlap.Internal.SmallVisitIntegration
public import LeanPractice.PathOverlap.Internal.IIDMeasurableVersions
import Mathlib.MeasureTheory.Integral.Prod

/-! Integration over a single coordinate, using the resampling argument from
`Internal.SmallVisitIntegration` with arbitrary bounded test functions. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical

namespace LeanPractice.PathOverlap.Internal.ConditionalSite
public section

theorem integral_update {J Ω : Type*} [DecidableEq J] [Countable J] [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : J → Ω → ℝ) (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (j : J) {F : (J → ℝ) → ℝ} (hm : Measurable F) (hb : ∀ η, 0 ≤ F η ∧ F η ≤ 1) :
    (∫ z, F (fun l => ω l z) ∂P) =
      ∫ z, ∫ t, F (Function.update (fun l => ω l z) j t) ∂ν ∂P := by
  obtain ⟨X, hX, hXi, hXl, he⟩ := exists_measurable_iid_versions P ν ω hi hl
  let R (p : Ω × Ω) (l : J) := refresh ({j} : Set J) X l p
  have hR : Measurable R := Measurable.of_eval (measurable_refresh _ hX)
  have hint : Integrable (fun p => F (R p)) (P.prod P) :=
    integrable_of_zero_le_le_one (hm.comp hR).aemeasurable (fun p => hb (R p))
  calc
    _ = ∫ z, F (fun l => X l z) ∂P :=
      integral_congr_ae (he.mono fun _ h => congrArg F h)
    _ = ∫ p, F (R p) ∂P.prod P :=
      ((identDistrib_refresh ({j} : Set J) hX hXi).comp hm).integral_eq
    _ = ∫ z, ∫ z', F (R (z, z')) ∂P ∂P := integral_prod _ hint
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [he] with z hz
      rw [hz]
      let η := fun l => X l z
      have hr (z' : Ω) : R (z, z') = Function.update η j (X j z') := by
        funext l
        by_cases h : l = j
        · subst l
          simp only [R, refresh, mem_singleton_iff, ite_eq_left rfl, Function.update_self]
        · simp only [R, refresh, mem_singleton_iff, ite_eq_right h, Function.update_of_ne h, η]
      simp_rw [hr]
      exact ((hXl j).comp (hm.comp (measurable_update η (a := j)))).integral_eq

/-- After averaging over the selected coordinate, both tests give the integral of
the visit weight over B, restricted to the exterior event A. -/
theorem integral_exterior_test {J Ω : Type*} [DecidableEq J] [Countable J] [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : J → Ω → ℝ) (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (j : J) {v : (J → ℝ) → ℝ} (hv : Measurable v) (hb : ∀ η, 0 ≤ v η ∧ v η ≤ 1)
    (hp : ∀ η, 0 < ∫ t, v (Function.update η j t) ∂ν)
    (B : Set ℝ) (hB : MeasurableSet B) :
    let q := fun η t => v (Function.update η j t)
    let m := fun η => ∫ t, q η t ∂ν
    let K := fun η => ∫ t in B, q η t / m η ∂ν
    Measurable K ∧
      ∀ (A : Set (J → ℝ)), MeasurableSet A →
        let ξ := fun z l => ω l z
        let outside := fun z => Function.update (ξ z) j 0
        (∫ z, if outside z ∈ A ∧ ω j z ∈ B then v (ξ z) else 0 ∂P) =
          ∫ z, if outside z ∈ A then v (ξ z) * K (outside z) else 0 ∂P := by
  intro q m K
  let out := fun η : J → ℝ => Function.update η j 0
  have hout : Measurable out := measurable_update_left
  have hq : Measurable (Function.uncurry q) :=
    hv.comp (measurable_update' (X := fun _ : J => ℝ) (a := j))
  have hm : Measurable m :=
    (hq.stronglyMeasurable.integral_prod_right (f := q) (ν := ν)).measurable
  have hk : Measurable K := by
    have hh : Measurable (Function.uncurry (fun η t => q η t / m η)) :=
      hq.div (hm.comp measurable_fst)
    exact (hh.stronglyMeasurable.integral_prod_right
      (f := fun η t => q η t / m η) (ν := ν.restrict B)).measurable
  have hkb (η : J → ℝ) : 0 ≤ K η ∧ K η ≤ 1 := by
    have hqi : Integrable (q η) ν :=
      integrable_of_zero_le_le_one (hv.comp (measurable_update η (a := j))).aemeasurable
        (fun t => hb (Function.update η j t))
    have hqn : 0 ≤ q η := fun t => (hb _).1
    change 0 ≤ ∫ t in B, q η t / m η ∂ν ∧ (∫ t in B, q η t / m η ∂ν) ≤ 1
    rw [integral_div]
    exact ⟨div_nonneg (integral_nonneg hqn) (hp η).le,
      (div_le_one (hp η)).2 (setIntegral_le_integral hqi (Eventually.of_forall hqn))⟩
  have heq (η : J → ℝ) : K (out η) = K η := by
    have he : q (out η) = q η := by
      funext t
      simp only [out, q, Function.update_idem]
    simp only [K, m, he]
  refine ⟨hk, ?_⟩
  intro A hA ξ outside
  let F := fun η : J → ℝ => if out η ∈ A ∧ η j ∈ B then v η else 0
  let G := fun η : J → ℝ => if out η ∈ A then v η * K (out η) else 0
  have hF : Measurable F :=
    hv.ite ((hout hA).inter (measurable_pi_apply j hB)) measurable_const
  have hG : Measurable G := (hv.mul (hk.comp hout)).ite (hout hA) measurable_const
  have hbF (η : J → ℝ) : 0 ≤ F η ∧ F η ≤ 1 := by
    dsimp only [F]
    split_ifs
    · exact hb η
    · exact ⟨le_rfl, zero_le_one⟩
  have hbG (η : J → ℝ) : 0 ≤ G η ∧ G η ≤ 1 := by
    dsimp only [G]
    split_ifs
    · exact ⟨mul_nonneg (hb η).1 (hkb (out η)).1,
        (mul_le_of_le_one_right (hb η).1 (hkb (out η)).2).trans (hb η).2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  change (∫ z, F (ξ z) ∂P) = ∫ z, G (ξ z) ∂P
  rw [integral_update ν P ω hi hl j hF hbF, integral_update ν P ω hi hl j hG hbG]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  let η := ξ z
  have hr (t : ℝ) : out (Function.update η j t) = out η := Function.update_idem _ _ _
  change (∫ t, F (Function.update η j t) ∂ν) = ∫ t, G (Function.update η j t) ∂ν
  by_cases h : out η ∈ A
  · simp only [F, G, hr, Function.update_self, h, true_and, ite_true]
    simp only [heq]
    change (∫ t, B.indicator (q η) t ∂ν) = ∫ t, q η t * K η ∂ν
    rw [integral_indicator hB, integral_mul_const]
    change _ = m η * (∫ t in B, q η t / m η ∂ν)
    rw [integral_div, ← mul_div_assoc, mul_div_cancel_left₀ _ (hp η).ne']
  · simp only [F, G, hr, h, false_and, ite_false]

end
end LeanPractice.PathOverlap.Internal.ConditionalSite
