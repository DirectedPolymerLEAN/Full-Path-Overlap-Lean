module

public import LeanPractice.PathOverlap.Internal.ConditionalSite.Weights

/-! A reachable site has positive visit probability in every field, including
after replacement of the selected coordinate. -/

open MeasureTheory Set
open scoped Classical NNReal

namespace LeanPractice.PathOverlap.Internal.ConditionalSite
public section

theorem visit_dichotomy {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) (x : LatticeSite d) :
    (∀ η, polymerVisitProbability hd β η k hk x = 0) ∨
    (∀ η, 0 < polymerVisitProbability hd β η k hk x) := by
  by_cases h : ∃ s : WalkSteps d N, walkPositionAt hd s k hk.2 = x
  · obtain ⟨s, hs⟩ := h
    right
    intro η
    apply Finset.sum_pos'
    · intro r _
      split_ifs
      · exact (polymerPathProbability_pos hd β η r).le
      · exact le_rfl
    · refine ⟨s, Finset.mem_univ _, ?_⟩
      rw [ite_eq_left hs]
      exact polymerPathProbability_pos hd β η s
  · left
    intro η
    exact Finset.sum_eq_zero fun s _ => ite_eq_right (fun hs => h ⟨s, hs⟩)

/-- The one-site update formula contains a factor independent of the site value.
Its cancellation uses positivity only in the reachable case. -/
theorem normalized_visit (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    let w := fun t : ℝ => Real.exp ((β : ℝ) * t) /
      (1 - a + a * Real.exp ((β : ℝ) * t))
    let q := fun t => a * w t
    let m := ∫ t, q t ∂ν
    Integrable q ν ∧ 0 < m ∧ Integrable w ν ∧ 0 < (∫ t, w t ∂ν) ∧
      (∀ t, q t / m = w t / (∫ r, w r ∂ν)) ∧ (∫ t, q t / m ∂ν) = 1 := by
  intro w q m
  obtain ⟨hi, hp⟩ := weight_integral ν β ha
  have hm : m = a * ∫ t, w t ∂ν := integral_const_mul _ _
  have hmp : 0 < m := hm.symm ▸ mul_pos ha.1 hp
  refine ⟨hi.const_mul _, hmp, hi, hp, ?_, ?_⟩
  · intro t
    rw [hm]
    exact mul_div_mul_left _ _ ha.1.ne'
  · rw [integral_div]
    exact div_self hmp.ne'

end
end LeanPractice.PathOverlap.Internal.ConditionalSite
