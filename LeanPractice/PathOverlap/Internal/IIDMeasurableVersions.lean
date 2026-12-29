module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! Simultaneous measurable versions of a countable iid real field. -/

open MeasureTheory ProbabilityTheory
namespace LeanPractice.PathOverlap.Internal
public section

theorem exists_measurable_iid_versions {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    (P : Measure Ω) (ν : Measure ℝ) (ω : ι → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) :
    ∃ X : ι → Ω → ℝ, (∀ j, Measurable (X j)) ∧ iIndepFun X P ∧
      (∀ j, IdentDistrib (X j) id P ν) ∧
      (∀ᵐ z ∂P, (fun j => ω j z) = (fun j => X j z)) := by
  let X (j : ι) := (hLaw j).aemeasurable_fst.mk (ω j)
  have hm (j : ι) : Measurable (X j) := (hLaw j).aemeasurable_fst.measurable_mk
  have hae (j : ι) : ω j =ᵐ[P] X j := (hLaw j).aemeasurable_fst.ae_eq_mk
  have hi : iIndepFun X P := iIndepFun.congr hae hIndep
  have hl (j : ι) : IdentDistrib (X j) id P ν :=
    (IdentDistrib.of_ae_eq (hLaw j).aemeasurable_fst (hae j)).symm.trans (hLaw j)
  refine ⟨X, hm, hi, hl, ?_⟩
  exact (ae_all_iff.2 hae).mono fun _ hz => funext hz

end
end LeanPractice.PathOverlap.Internal
