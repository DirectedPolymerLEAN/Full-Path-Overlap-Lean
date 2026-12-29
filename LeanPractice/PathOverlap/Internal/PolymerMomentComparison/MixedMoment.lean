module

public import LeanPractice.PathOverlap.Internal.PolymerMomentComparison.PathPairs
public import LeanPractice.PathOverlap.Frozen.WalkPinning.PartitionFunction

/-! Average the integrable two-path product over the second walk. The result is
exactly the approved free-end walk-pinning partition at reward log(1+chi). -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal
namespace LeanPractice.PathOverlap.Internal.PolymerMomentComparison
public section

theorem path_partition_moments {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (hχ : normalizedDisorderWeightVariance ν β hExp ≠ ∞)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hI : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (s : WalkSteps d N) :
    Integrable (fun z =>
      (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * polymerPathWeight hd β (fun j => ω j z) s) *
      normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N) P ∧
    (∫ z,
      (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * polymerPathWeight hd β (fun j => ω j z) s) *
      normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N ∂P) =
      walkPinningPartitionFunction hd
        (Real.log (1 + (normalizedDisorderWeightVariance ν β hExp).toReal)) s := by
  let D (r : WalkSteps d N) (z : Ω) :=
    Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * polymerPathWeight hd β (fun j => ω j z) r
  let W (z : Ω) := normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N
  let c : ℝ := (2 * (d : ℝ)) ^ N
  let m : ℝ := 1 + (normalizedDisorderWeightVariance ν β hExp).toReal
  have hm : 0 < m := add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg
  have hp (t : WalkSteps d N) :
      Integrable (fun z => D s z * D t z) P ∧
      (∫ z, D s z * D t z ∂P) = m ^ walkCollisionCount hd s t :=
    path_pair_moments hd ν β hExp hχ P ω hI hLaw s t
  have heq (z : Ω) : D s z * W z = (∑ t : WalkSteps d N, D s z * D t z) / c := by
    dsimp only [W]
    rw [normalized_partition_as_average hd ν β hExp]
    change D s z * ((∑ t : WalkSteps d N, D t z) / c) = _
    rw [← mul_div_assoc, Finset.mul_sum]
  have hint : Integrable (fun z => (∑ t : WalkSteps d N, D s z * D t z) / c) P :=
    (integrable_finsetSum _ (fun t _ => (hp t).1)).div_const c
  constructor
  · exact hint.congr (.of_forall fun z => (heq z).symm)
  · change (∫ z, D s z * W z ∂P) = _
    rw [integral_congr_ae (.of_forall heq), integral_div,
      integral_finsetSum _ (fun t _ => (hp t).1)]
    change (∑ t : WalkSteps d N, ∫ z, D s z * D t z ∂P) / c =
      (∑ t : WalkSteps d N, Real.exp (Real.log m * (walkCollisionCount hd s t : ℝ))) / c
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [(hp t).2]
    symm
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hm]

end
end LeanPractice.PathOverlap.Internal.PolymerMomentComparison
