module

public import LeanPractice.PathOverlap.Internal.WalkGreenFiniteness

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap.Internal
public section

theorem walkCollisionGreenFunction_spec : (
∀ (d : ℕ) (hd : 0 < d),
  (walkCollisionGreenFunction hd =
    ∑' j : ℕ+, ENNReal.ofReal
      ((∑ s : WalkSteps d (2 * (j : ℕ)),
        if walkPositionAt hd s (2 * (j : ℕ)) (le_refl (2 * (j : ℕ))) = 0
          then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ (2 * (j : ℕ)))) ∧
    (3 ≤ d → walkCollisionGreenFunction hd < ⊤)
) := by
  intro d hd
  exact ⟨walkCollisionGreenFunction_identity hd, fun hd3 => walkCollisionGreenFunction_lt_top hd hd3⟩

end
end LeanPractice.PathOverlap.Internal
