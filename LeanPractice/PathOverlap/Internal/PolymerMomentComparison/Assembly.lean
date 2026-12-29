module

public import LeanPractice.PathOverlap.Internal.PolymerMomentComparison.MixedMoment
public import LeanPractice.PathOverlap.Internal.PolymerMomentComparison.FiniteMoment

/-! All actual-model producers for the finite polymer/pinning moment comparison.
The source-facing statement adds no density, mixed-moment or measurability premise. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal
namespace LeanPractice.PathOverlap.Internal.PolymerMomentComparison
public section

theorem normalized_moment_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (hχ : normalizedDisorderWeightVariance ν β hExp ≠ ∞)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hI : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ)
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    Integrable (fun z => Real.rpow
      (normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N) (1 + γ)) P ∧
    (∫ z, Real.rpow
      (normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N) (1 + γ) ∂P) ≤
      (∑ s : WalkSteps d N, Real.rpow
        (walkPinningPartitionFunction hd
          (Real.log (1 + (normalizedDisorderWeightVariance ν β hExp).toReal)) s) γ) /
        (2 * (d : ℝ)) ^ N := by
  let D (s : WalkSteps d N) (z : Ω) :=
    Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * polymerPathWeight hd β (fun j => ω j z) s
  let W (z : Ω) := normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N
  have hD (s : WalkSteps d N) (z : Ω) : 0 ≤ D s z :=
    (path_density_pos hd ν β (fun j => ω j z) s).le
  have hDi (s : WalkSteps d N) : Integrable (D s) P :=
    path_density_integrable hd ν β hExp P ω hI hLaw s
  have hDm (s : WalkSteps d N) : (∫ z, D s z ∂P) = 1 :=
    integral_path_density hd ν β hExp P ω hI hLaw s
  have hW (z : Ω) : 0 < W z := normalized_partition_pos hd ν β hExp (fun j => ω j z) N
  have hWa (z : Ω) : W z = (∑ s : WalkSteps d N, D s z) / (2 * (d : ℝ)) ^ N :=
    normalized_partition_as_average hd ν β hExp (fun j => ω j z) N
  have hDW (s : WalkSteps d N) : Integrable (fun z => D s z * W z) P :=
    (path_partition_moments hd ν β hExp hχ P ω hI hLaw s).1
  have hc : 0 < (2 * (d : ℝ)) ^ N :=
    pow_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hd)) N
  obtain ⟨hint, hbound⟩ := finite_density_moment P D W _ hc hD hDi hDm hW hWa hDW γ hγ hγ1
  constructor
  · exact hint
  · refine hbound.trans_eq ?_
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg (fun r : ℝ => Real.rpow r γ)
      (path_partition_moments hd ν β hExp hχ P ω hI hLaw s).2

end
end LeanPractice.PathOverlap.Internal.PolymerMomentComparison
