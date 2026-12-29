module

public import LeanPractice.PathOverlap.Internal.FinitePolymerOverlap

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology NNReal
set_option linter.unusedVariables false
namespace LeanPractice.PathOverlap.Internal
public section
universe u

public theorem expectedIntervalOverlap_eq_sum_polymerPathProbability_mul_conditionalOverlap : (
∀ (d : ℕ) (hd : 0 < d) (β : ℝ≥0) (hβ : 0 < β)
  (ω : ℕ+ × LatticeSite d → ℝ)
  (N : ℕ) (hN : 0 < N)
  (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N),
  expectedIntervalOverlap (N := N) hd β ω a b ha hab hb =
    ∑ s : WalkSteps d N,
      polymerPathProbability hd β ω N s *
        conditionalOverlap hd β ω a b ha hab hb s
) := by
  intro d hd β hβ ω N hN a b ha hab hb
  unfold expectedIntervalOverlap conditionalOverlap
  simp_rw [sum_sq_polymerVisitProbability]
  rw [Finset.sum_comm]
  simp only [Finset.sum_div, Finset.mul_sum, mul_div_assoc]

end
end LeanPractice.PathOverlap.Internal
