module

public import LeanPractice.PathOverlap.Internal.EndpointPartitionKernel
import Mathlib.Tactic

/-! Measurability and time locality for the existing endpoint partition functions.

No partition-function definition is changed. The finite-maximum characterization
is the approved existing `normalizedPartitionFunctionMaxima_spec`; point
measurability reuses the endpoint-kernel coefficient theorem.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace LeanPractice.PathOverlap.Internal
public section

theorem normalizedPointToPointPartitionFunction_congr_before {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    {η ζ : ℕ+ × LatticeSite d → ℝ} (N : ℕ)
    (h : ∀ j, j.1.val ≤ N → η j = ζ j) (x : LatticeSite d) :
    normalizedPointToPointPartitionFunction hd ν β hExp η N x =
      normalizedPointToPointPartitionFunction hd ν β hExp ζ N x := by
  classical
  unfold normalizedPointToPointPartitionFunction pointToPointPartitionFunction
  apply congrArg (fun a : ℝ => Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
    (a / (2 * (d : ℝ)) ^ N))
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : walkPositionAt hd s N le_rfl = x
  · simp only [ite_eq_left hs]
    exact polymerPathWeight_congr_before hd β h s
  · simp only [ite_eq_right hs]

theorem measurable_normalizedPointToPointPartitionFunction {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ j, Measurable (ω j))
    (N : ℕ) (x : LatticeSite d) :
    Measurable (fun z => normalizedPointToPointPartitionFunction hd ν β hExp
      (fun j => ω j z) N x) := by
  simpa only [endpointPartitionKernel_coeff] using
    measurable_endpointPartitionKernel_coeff_throughTime hd ν β hExp ω N (fun j _ => hm j) x

theorem lt_normalizedPointToPointPartitionFunctionMax_iff {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (η : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (v : ℝ) :
    v < normalizedPointToPointPartitionFunctionMax hd ν β hExp η N ↔
      ∃ n ≤ N, ∃ x, v < normalizedPointToPointPartitionFunction hd ν β hExp η n x := by
  constructor
  · intro h
    obtain ⟨n, hn, x, hx⟩ := (normalizedPartitionFunctionMaxima_spec d hd ν β hExp η N).1.2.2.2
    exact ⟨n, hn, x, hx.symm ▸ h⟩
  · rintro ⟨n, hn, x, hx⟩
    exact hx.trans_le ((normalizedPartitionFunctionMaxima_spec d hd ν β hExp η N).1.2.2.1 n hn x)

theorem measurableSet_lt_normalizedPointToPointPartitionFunctionMax {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν) (N : ℕ) (v : ℝ) :
    MeasurableSet {η : ℕ+ × LatticeSite d → ℝ |
      v < normalizedPointToPointPartitionFunctionMax hd ν β hExp η N} := by
  have heq : {η : ℕ+ × LatticeSite d → ℝ |
      v < normalizedPointToPointPartitionFunctionMax hd ν β hExp η N} =
      ⋃ n, ⋃ (_hn : n ≤ N), ⋃ x, {η : ℕ+ × LatticeSite d → ℝ |
        v < normalizedPointToPointPartitionFunction hd ν β hExp η n x} := by
    ext η
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    exact lt_normalizedPointToPointPartitionFunctionMax_iff hd ν β hExp η N v
  rw [heq]
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iUnion
  intro _
  apply MeasurableSet.iUnion
  intro x
  have hm := measurable_endpointPartitionKernel_coeff_throughTime hd ν β hExp
    (fun (j : ℕ+ × LatticeSite d) (η : (ℕ+ × LatticeSite d) → ℝ) => η j)
    n (fun j _ => measurable_pi_apply j) x
  have hp : Measurable (fun η : (ℕ+ × LatticeSite d) → ℝ =>
      normalizedPointToPointPartitionFunction hd ν β hExp η n x) := by
    simpa only [endpointPartitionKernel_coeff] using hm
  exact measurableSet_lt measurable_const hp

end
end LeanPractice.PathOverlap.Internal
