module

public import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod

/-! Elementary iid reindexing and independent resampling of a set of coordinates. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal

@[expose] public section

theorem identDistrib_reindex {Ω J : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {X : J → Ω → ℝ} (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hLaw : ∀ j, IdentDistrib (X j) id P ν) {f : J → J} (hf : Function.Injective f) :
    IdentDistrib (fun z j => X (f j) z) (fun z j => X j z) P P := by
  refine ⟨(Measurable.of_eval fun j => hm (f j)).aemeasurable,
    (Measurable.of_eval hm).aemeasurable, ?_⟩
  have hMap (j : J) : P.map (X j) = ν := by
    rw [(hLaw j).map_eq, Measure.map_id]
  rw [(hi.precomp hf).map_fun_eq_infinitePi_map (fun j => hm (f j)),
    hi.map_fun_eq_infinitePi_map hm]
  simp only [hMap]

noncomputable def refresh {α J : Type*} (S : Set J) (X : J → α → ℝ) (j : J) (w : α × α) : ℝ :=
  if j ∈ S then X j w.2 else X j w.1

theorem measurable_refresh {α J : Type*} [MeasurableSpace α] (S : Set J)
    {X : J → α → ℝ} (hm : ∀ j, Measurable (X j)) (j : J) :
    Measurable (refresh S X j) := by
  change Measurable (fun w => refresh S X j w)
  by_cases hj : j ∈ S
  · simpa only [refresh, ite_eq_left hj, Function.comp_def] using (hm j).comp measurable_snd
  · simpa only [refresh, ite_eq_right hj, Function.comp_def] using (hm j).comp measurable_fst

theorem integrable_refresh {α J : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] (S : Set J)
    {X : J → α → ℝ} (hi : ∀ j, Integrable (X j) P) (j : J) :
    Integrable (refresh S X j) (P.prod P) := by
  change Integrable (fun w => refresh S X j w) (P.prod P)
  by_cases hj : j ∈ S
  · simpa only [refresh, ite_eq_left hj, Function.comp_def] using
      (measurePreserving_snd (μ := P) (ν := P)).integrable_comp (hi j).aestronglyMeasurable
        |>.2 (hi j)
  · simpa only [refresh, ite_eq_right hj, Function.comp_def] using
      (measurePreserving_fst (μ := P) (ν := P)).integrable_comp (hi j).aestronglyMeasurable
        |>.2 (hi j)

theorem identDistrib_refresh {α J : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] (S : Set J) {X : J → α → ℝ} (hm : ∀ j, Measurable (X j))
    (hind : iIndepFun X P) :
    IdentDistrib (fun z j => X j z) (fun w j => refresh S X j w) P (P.prod P) := by
  let F (z : α) (j : (Sᶜ : Set J)) := X j.val z
  let G (z : α) (j : S) := X j.val z
  have hF : Measurable F := Measurable.of_eval fun j => hm j.val
  have hG : Measurable G := Measurable.of_eval fun j => hm j.val
  have hind' : IndepFun F G P := hind.indepFun_set _ _ disjoint_compl_left hm
  have hV : Measurable (Prod.map F G) :=
    (hF.comp measurable_fst).prodMk (hG.comp measurable_snd)
  have hDist : IdentDistrib (fun z => (F z, G z)) (Prod.map F G) P (P.prod P) :=
    ⟨(hF.prodMk hG).aemeasurable, hV.aemeasurable,
      (hind'.map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).trans
        (Measure.map_prod_map P P hF hG)⟩
  let join (w : ((Sᶜ : Set J) → ℝ) × (S → ℝ)) (j : J) :=
    if h : j ∈ S then w.2 ⟨j, h⟩ else w.1 ⟨j, h⟩
  have hJoin : Measurable join := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ S
    · simpa only [join, dite_eq_left hj, Function.comp_def] using
        (measurable_pi_apply (⟨j, hj⟩ : S)).comp
          (measurable_snd : Measurable (Prod.snd : ((Sᶜ : Set J) → ℝ) × (S → ℝ) → S → ℝ))
    · simpa only [join, dite_eq_right hj, Function.comp_def] using
        (measurable_pi_apply (⟨j, hj⟩ : (Sᶜ : Set J))).comp
          (measurable_fst : Measurable (Prod.fst : ((Sᶜ : Set J) → ℝ) × (S → ℝ) → (Sᶜ : Set J) → ℝ))
  have h1 : join ∘ (fun z => (F z, G z)) = (fun z j => X j z) := by
    funext z j
    by_cases hj : j ∈ S <;> simp [join, hj, F, G]
  have h2 : join ∘ Prod.map F G = (fun w j => refresh S X j w) := by
    funext w j
    by_cases hj : j ∈ S <;> simp [join, refresh, hj, F, G]
  rw [← h1, ← h2]
  exact hDist.comp hJoin


end
end LeanPractice.PathOverlap.Internal
