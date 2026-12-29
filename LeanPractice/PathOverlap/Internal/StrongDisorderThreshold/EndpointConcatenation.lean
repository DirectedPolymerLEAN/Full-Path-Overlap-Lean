module

public import LeanPractice.PathOverlap.Internal.PathConcatenation
public import LeanPractice.PathOverlap.Internal.FinitePartitionMaxima
import Mathlib.Tactic

/-! Point-to-point concatenation for the original disorder field. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LeanPractice.PathOverlap.Internal
public section

theorem pointToPointPartitionFunction_append_ge {d M N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (η : ℕ+ × LatticeSite d → ℝ) (x y : LatticeSite d) :
    pointToPointPartitionFunction hd β η M x *
      pointToPointPartitionFunction hd β (η ∘ shiftIndex M x) N y ≤
      pointToPointPartitionFunction hd β η (M + N) (x + y) := by
  classical
  let e : WalkSteps d M × WalkSteps d N ≃ WalkSteps d (M + N) :=
    Fin.appendEquiv M N
  have hsum :
      (∑ s : WalkSteps d M,
        if walkPositionAt hd s M le_rfl = x then polymerPathWeight hd β η s else 0) *
      (∑ t : WalkSteps d N,
        if walkPositionAt hd t N le_rfl = y then
          polymerPathWeight hd β (η ∘ shiftIndex M x) t else 0) ≤
      ∑ u : WalkSteps d (M + N),
        if walkPositionAt hd u (M + N) le_rfl = x + y then
          polymerPathWeight hd β η u else 0 := by
    rw [← e.sum_comp]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    change (if walkPositionAt hd s M le_rfl = x then polymerPathWeight hd β η s else 0) *
      (if walkPositionAt hd t N le_rfl = y then
        polymerPathWeight hd β (η ∘ shiftIndex M x) t else 0) ≤
      if walkPositionAt hd (Fin.append s t) (M + N) le_rfl = x + y then
        polymerPathWeight hd β η (Fin.append s t) else 0
    by_cases hs : walkPositionAt hd s M le_rfl = x
    · by_cases ht : walkPositionAt hd t N le_rfl = y
      · have hpos : walkPositionAt hd (Fin.append s t) (M + N) le_rfl = x + y := by
          rw [walkPositionAt_append_right hd s t N le_rfl, hs, ht]
        rw [ite_eq_left hs, ite_eq_left ht, ite_eq_left hpos, polymerPathWeight_append, hs]
      · rw [ite_eq_right ht, mul_zero]
        split_ifs
        · exact (Real.exp_pos _).le
        · exact le_rfl
    · rw [ite_eq_right hs, zero_mul]
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
  unfold pointToPointPartitionFunction
  rw [div_mul_div_comm, ← pow_add]
  exact div_le_div_of_nonneg_right hsum (by positivity)

theorem normalizedPointToPointPartitionFunction_append_ge {d M N : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun z : ℝ => Real.exp ((β : ℝ) * z)) ν)
    (η : ℕ+ × LatticeSite d → ℝ) (x y : LatticeSite d) :
    normalizedPointToPointPartitionFunction hd ν β hExp η M x *
      normalizedPointToPointPartitionFunction hd ν β hExp (η ∘ shiftIndex M x) N y ≤
      normalizedPointToPointPartitionFunction hd ν β hExp η (M + N) (x + y) := by
  have he : Real.exp (-(M : ℝ) * cgf id ν (β : ℝ)) *
      Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) =
      Real.exp (-((M + N : ℕ) : ℝ) * cgf id ν (β : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  unfold normalizedPointToPointPartitionFunction
  calc
    _ = (Real.exp (-(M : ℝ) * cgf id ν (β : ℝ)) *
        Real.exp (-(N : ℝ) * cgf id ν (β : ℝ))) *
      (pointToPointPartitionFunction hd β η M x *
        pointToPointPartitionFunction hd β (η ∘ shiftIndex M x) N y) := by ring
    _ = _ := by rw [he]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pointToPointPartitionFunction_append_ge hd β η x y) (Real.exp_pos _).le

end
end LeanPractice.PathOverlap.Internal
