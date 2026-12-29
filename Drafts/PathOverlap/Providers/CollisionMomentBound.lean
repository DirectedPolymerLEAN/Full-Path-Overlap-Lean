module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import LeanPractice.PathOverlap.RevisedDefinitions
public import LeanPractice.PathOverlap.NormalizedDisorder
public import LeanPractice.PathOverlap.WalkCollisionDefinitions
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction

public import LeanPractice.PathOverlap.WalkPinningDefinitions
import Drafts.PathOverlap.Frozen.WalkPinningCriticalMoment
import Drafts.PathOverlap.Frozen.PolymerWalkPinningMomentComparison
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

namespace CollisionMomentBounds

/-- The extended threshold forces a finite variance and the real reward bound.
The actual Green function's positivity is supplied by its existing proved API. -/
theorem threshold_variance_bound (χ G : ℝ≥0∞) (hG : 0 < G.toReal)
    (hχG : χ * G ≤ 1) : χ ≠ ∞ ∧ χ.toReal ≤ G.toReal⁻¹ := by
  have hG0 : G ≠ 0 := by
    intro h
    rw [h, ENNReal.toReal_zero] at hG
    exact (lt_irrefl 0) hG
  constructor
  · intro h
    rw [h, ENNReal.top_mul hG0] at hχG
    exact (not_le_of_gt ENNReal.one_lt_top) hχG
  · have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hχG
    rw [ENNReal.toReal_mul, ENNReal.toReal_one] at hreal
    simpa only [one_div] using (le_div_iff₀ hG).2 hreal

/-- Average finite walk-pinning moments increase with the variance parameter. -/
theorem averaged_moment_mono_variance {d : ℕ} (hd : 0 < d) (N : ℕ)
    {a b γ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hγ : 0 ≤ γ) :
    (∑ s : WalkSteps d N, Real.rpow
      (walkPinningPartitionFunction hd (Real.log (1 + a)) s) γ) /
        (2 * (d : ℝ)) ^ N ≤
    (∑ s : WalkSteps d N, Real.rpow
      (walkPinningPartitionFunction hd (Real.log (1 + b)) s) γ) /
        (2 * (d : ℝ)) ^ N := by
  have hlog : Real.log (1 + a) ≤ Real.log (1 + b) :=
    Real.log_le_log (by linarith) (by linarith)
  apply div_le_div_of_nonneg_right _ (pow_nonneg (by positivity) N)
  apply Finset.sum_le_sum
  intro s _
  simpa only [Real.rpow_eq_pow] using Real.rpow_le_rpow
    (walkPinningPartitionFunction_pos hd (Real.log (1 + a)) s).le
    (walkPinningPartitionFunction_mono_reward hd s hlog) hγ

end CollisionMomentBounds

theorem uniform_normalized_partition_moment_of_variance_mul_green_le_one : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (hd3 : 3 ≤ d) (β : AdmissibleTemperature ν),
  let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  normalizedDisorderWeightVariance ν β₀ β.property.2 * walkCollisionGreenFunction hd ≤ 1 →
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P)
      (_hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ),
      Integrable (fun z => Real.rpow
        (normalizedPartitionFunction hd ν β₀ β.property.2 (fun j => ω j z) N)
        (1 + γ)) P ∧
      (∫ z, Real.rpow
        (normalizedPartitionFunction hd ν β₀ β.property.2 (fun j => ω j z) N)
        (1 + γ) ∂P) ≤ C
) :=
by
  intro ν _ _ _ _ d hd hd3 β
  dsimp only
  intro hχG
  obtain ⟨hχ, hparam⟩ := CollisionMomentBounds.threshold_variance_bound
    (normalizedDisorderWeightVariance ν ⟨β.val, β.property.1.le⟩ β.property.2)
    (walkCollisionGreenFunction hd) (walkCollisionGreenFunction_toReal_pos hd hd3) hχG
  obtain ⟨γ, hγ, hγ1, C, hC, hbound⟩ :=
    LeanPractice.PathOverlap.uniform_walk_pinning_fractional_moment_at_collision_threshold d hd hd3
  refine ⟨γ, hγ, hγ1, C, hC, ?_⟩
  intro Ω _ P _ ω hI hLaw N
  obtain ⟨hint, hfinite⟩ :=
    LeanPractice.PathOverlap.normalized_partition_one_add_moment_le_walk_pinning_moment
      ν d hd β hχ γ hγ hγ1 Ω P ω hI hLaw N
  refine ⟨hint, hfinite.trans ?_⟩
  exact (CollisionMomentBounds.averaged_moment_mono_variance hd N
    ENNReal.toReal_nonneg hparam hγ.le).trans (hbound N)

end
end LeanPractice.PathOverlap.Internal
