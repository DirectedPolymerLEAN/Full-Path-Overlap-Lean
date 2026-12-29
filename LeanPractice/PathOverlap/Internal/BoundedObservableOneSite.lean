module

public import LeanPractice.PathOverlap.Internal.WeightedOneSiteIntegration
public import LeanPractice.PathOverlap.Internal.AuxiliaryIntervalGibbs
import Mathlib.Tactic.Ring

/-! One-coordinate integration of the bounded observable under original polymer weights. -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace LeanPractice.PathOverlap.Internal
public section

theorem integrable_bounded_disorder_observable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : AEMeasurable X P) :
    Integrable (fun z => boundedDisorderObservable (X z)) P := by
  have hm := continuous_boundedDisorderObservable.measurable.comp_aemeasurable hX
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    simpa only [Real.norm_eq_abs, Function.comp_apply] using abs_boundedDisorderObservable_le_one (X z)

theorem integral_weighted_one_site_bounded_observable_deficit_le {J Ω : Type*} [DecidableEq J]
    [MeasurableSpace Ω] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : J → Ω → ℝ)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hl : ∀ j, IdentDistrib (X j) id P ν)
    (j : J) (β a m ε K : ℝ) (f q : (J → ℝ) → ℝ)
    (hf : Measurable f) (hq : Measurable q) (M : ℝ)
    (hfb : ∀ η, 0 ≤ f η ∧ f η ≤ M) (hqb : ∀ η, 0 ≤ q η ∧ q η ≤ 1)
    (hrep : ∀ η : J → ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∃ α ∈ Icc (0 : ℝ) 1, ∃ c ∈ Icc (0 : ℝ) 1, ∀ u : ℝ,
        f (Function.update η j u) = C * oneVariableWeight a α c (Real.exp (β * u)) ∧
        q (Function.update η j u) = oneVariableVisit α (Real.exp (β * u)))
    (hscalar : ∀ α ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      (∫ x, oneVariableWeight a α c (Real.exp (β * x)) * (m - boundedDisorderObservable x) ∂ν) ≤
        ε * (∫ x, oneVariableWeight a α c (Real.exp (β * x)) ∂ν) +
        K * (∫ x, oneVariableWeight a α c (Real.exp (β * x)) *
          oneVariableVisit α (Real.exp (β * x)) ∂ν)) :
    (∫ z, f (fun k => X k z) * (m - boundedDisorderObservable (X j z)) ∂P) ≤
      ε * (∫ z, f (fun k => X k z) ∂P) +
      K * (∫ z, f (fun k => X k z) * q (fun k => X k z) ∂P) := by
  let F (η : J → ℝ) := f η * (m - boundedDisorderObservable (η j))
  let G (η : J → ℝ) := f η * q η
  have hF : Measurable F := hf.mul (measurable_const.sub (continuous_boundedDisorderObservable.measurable.comp (measurable_pi_apply j)))
  have hG : Measurable G := hf.mul hq
  have hfield : Measurable (fun z k => X k z) := Measurable.of_eval hm
  have hif : Integrable (fun z => f (fun k => X k z)) P := by
    refine (integrable_const M).mono' (hf.comp hfield).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfb _).1]
      exact (hfb _).2
  have hiF : Integrable (fun z => F (fun k => X k z)) P :=
    ((integrable_const m).sub (integrable_bounded_disorder_observable P (X j) (hl j).aemeasurable_fst)).bdd_mul
      (hf.comp hfield).aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfb _).1]; exact (hfb _).2)
  have hiG : Integrable (fun z => G (fun k => X k z)) P :=
    hif.mul_bdd (hq.comp hfield).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hqb _).1]; exact (hqb _).2)
  let R (w : Ω × Ω) (k : J) := refresh ({j} : Set J) X k w
  have hdist := identDistrib_refresh ({j} : Set J) hm hi
  have hiFR : Integrable (fun w => F (R w)) (P.prod P) := (hdist.comp hF).integrable_snd hiF
  have hifR : Integrable (fun w => f (R w)) (P.prod P) := (hdist.comp hf).integrable_snd hif
  have hiGR : Integrable (fun w => G (R w)) (P.prod P) := (hdist.comp hG).integrable_snd hiG
  have heF := (hdist.comp hF).integral_eq
  have hef := (hdist.comp hf).integral_eq
  have heG := (hdist.comp hG).integral_eq
  change (∫ z, F (fun k => X k z) ∂P) = ∫ w, F (R w) ∂P.prod P at heF
  change (∫ z, f (fun k => X k z) ∂P) = ∫ w, f (R w) ∂P.prod P at hef
  change (∫ z, G (fun k => X k z) ∂P) = ∫ w, G (R w) ∂P.prod P at heG
  change (∫ z, F (fun k => X k z) ∂P) ≤
    ε * (∫ z, f (fun k => X k z) ∂P) + K * (∫ z, G (fun k => X k z) ∂P)
  rw [heF, hef, heG, integral_prod _ hiFR, integral_prod _ hifR, integral_prod _ hiGR,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hifR.integral_prod_left.const_mul ε) (hiGR.integral_prod_left.const_mul K)]
  apply integral_mono hiFR.integral_prod_left
    ((hifR.integral_prod_left.const_mul ε).add (hiGR.integral_prod_left.const_mul K))
  intro z
  change (∫ z', F (R (z, z')) ∂P) ≤
    ε * (∫ z', f (R (z, z')) ∂P) + K * (∫ z', G (R (z, z')) ∂P)
  let η : J → ℝ := fun k => X k z
  obtain ⟨C, hC, α, hα, c, hc, hrepresent⟩ := hrep η
  have hr (z' : Ω) : R (z, z') = Function.update η j (X j z') := by
    funext k
    by_cases h : k = j
    · subst k
      simp only [R, refresh, Set.mem_singleton_iff, ite_eq_left rfl, Function.update_self]
    · simp only [R, refresh, Set.mem_singleton_iff, ite_eq_right h, Function.update_of_ne h, η]
  have hfu (z' : Ω) : f (R (z, z')) =
      C * oneVariableWeight a α c (Real.exp (β * X j z')) := by
    rw [hr]; exact (hrepresent _).1
  have hqu (z' : Ω) : q (R (z, z')) = oneVariableVisit α (Real.exp (β * X j z')) := by
    rw [hr]; exact (hrepresent _).2
  have hFu (z' : Ω) : F (R (z, z')) =
      C * (oneVariableWeight a α c (Real.exp (β * X j z')) * (m - boundedDisorderObservable (X j z'))) := by
    dsimp only [F]
    rw [hfu, hr, Function.update_self, mul_assoc]
  have hGu (z' : Ω) : G (R (z, z')) = C *
      (oneVariableWeight a α c (Real.exp (β * X j z')) *
        oneVariableVisit α (Real.exp (β * X j z'))) := by
    dsimp only [G]
    rw [hfu, hqu, mul_assoc]
  simp only [hFu, hGu, hfu]
  have hmV := measurable_oneVariableWeight β a α c
  have hmQ := measurable_oneVariableVisit β α
  have hVF : Measurable (fun x : ℝ => oneVariableWeight a α c (Real.exp (β * x)) * (m - boundedDisorderObservable x)) :=
    hmV.mul (measurable_const.sub continuous_boundedDisorderObservable.measurable)
  have hVQ := hmV.mul hmQ
  have eF := ((hl j).comp hVF).integral_eq
  have ef := ((hl j).comp hmV).integral_eq
  have eG := ((hl j).comp hVQ).integral_eq
  simp only [Function.comp_def, id_eq, Pi.mul_apply] at eF ef eG
  rw [integral_const_mul, integral_const_mul, integral_const_mul, eF, ef, eG]
  calc
    C * (∫ x, oneVariableWeight a α c (Real.exp (β * x)) * (m - boundedDisorderObservable x) ∂ν) ≤
        C * (ε * (∫ x, oneVariableWeight a α c (Real.exp (β * x)) ∂ν) +
          K * (∫ x, oneVariableWeight a α c (Real.exp (β * x)) *
            oneVariableVisit α (Real.exp (β * x)) ∂ν)) :=
      mul_le_mul_of_nonneg_left (hscalar α hα c hc) hC
    _ = _ := by ring

end
end LeanPractice.PathOverlap.Internal
