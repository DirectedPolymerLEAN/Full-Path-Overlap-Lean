module

public import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.EndpointRestart

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem endpoint_max_tail_restart : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (d : ℕ) (hd : 0 < d) (β : ℝ≥0)
  (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
  (v : ℝ) (hv : 1 < v) (L : ℕ+) (p : ℝ≥0∞)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P)
  (_hLaw : ∀ j, IdentDistrib (ω j) id P ν),
  p ≤ P {z | v < normalizedPointToPointPartitionFunctionMax hd ν β hExp
    (fun j => ω j z) L.val} →
  ∀ k : ℕ+,
    p ^ k.val ≤
      P {z | v ^ k.val < normalizedPointToPointPartitionFunctionMax hd ν β hExp
        (fun j => ω j z) (k.val * L.val)}
) := by
  exact LeanPractice.PathOverlap.Internal.endpoint_max_tail_restart_core

end
end LeanPractice.PathOverlap.Internal
