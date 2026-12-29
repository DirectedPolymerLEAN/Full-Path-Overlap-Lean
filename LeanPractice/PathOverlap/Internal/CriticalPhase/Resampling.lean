module

public import LeanPractice.PathOverlap.Internal.SmallVisitIntegration
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Comparing expectations after resampling one site

Adapt the resampling argument of `Internal.integral_one_site_restriction_le`.
Here both observables are bounded by one. The comparison under the one-site
law can be proved with the remaining environment fixed.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical

namespace LeanPractice.PathOverlap.Internal.CriticalPhase
public section

theorem integral_le_of_update {J Ω : Type*} [DecidableEq J] [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : J → Ω → ℝ) (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hl : ∀ j, IdentDistrib (X j) id P ν)
    (j : J) (f g : (J → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ η, 0 ≤ f η ∧ f η ≤ 1) (bg : ∀ η, 0 ≤ g η ∧ g η ≤ 1)
    (hu : ∀ η, (∫ x, f (Function.update η j x) ∂ν) ≤
      ∫ x, g (Function.update η j x) ∂ν) :
    (∫ z, f (fun i => X i z) ∂P) ≤ ∫ z, g (fun i => X i z) ∂P := by
  let R (w : Ω × Ω) (i : J) := refresh ({j} : Set J) X i w
  have hR : Measurable R := Measurable.of_eval (measurable_refresh _ hm)
  have hfi : Integrable (fun w => f (R w)) (P.prod P) :=
    integrable_of_zero_le_le_one (hf.comp hR).aemeasurable (fun w => bf (R w))
  have hgi : Integrable (fun w => g (R w)) (P.prod P) :=
    integrable_of_zero_le_le_one (hg.comp hR).aemeasurable (fun w => bg (R w))
  have hd := identDistrib_refresh ({j} : Set J) hm hi
  have hef : (∫ z, f (fun i => X i z) ∂P) = ∫ w, f (R w) ∂P.prod P :=
    (hd.comp hf).integral_eq
  have heg : (∫ z, g (fun i => X i z) ∂P) = ∫ w, g (R w) ∂P.prod P :=
    (hd.comp hg).integral_eq
  rw [hef, heg, integral_prod _ hfi, integral_prod _ hgi]
  apply integral_mono hfi.integral_prod_left hgi.integral_prod_left
  intro z
  let η : J → ℝ := fun i => X i z
  have hr (w : Ω) : R (z, w) = Function.update η j (X j w) := by
    funext i
    by_cases h : i = j
    · subst i
      simp only [R, refresh, Set.mem_singleton_iff, ite_eq_left rfl, Function.update_self]
    · simp only [R, refresh, Set.mem_singleton_iff, ite_eq_right h, Function.update_of_ne h, η]
  have he (q : (J → ℝ) → ℝ) (hq : Measurable q) :
      (∫ w, q (R (z, w)) ∂P) = ∫ x, q (Function.update η j x) ∂ν := by
    simp_rw [hr]
    exact ((hl j).comp (hq.comp (measurable_update η (a := j)))).integral_eq
  exact (he f hf).le.trans ((hu η).trans (he g hg).ge)

end
end LeanPractice.PathOverlap.Internal.CriticalPhase
