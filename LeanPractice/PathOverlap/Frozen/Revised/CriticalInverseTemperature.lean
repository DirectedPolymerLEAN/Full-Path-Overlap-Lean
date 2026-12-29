module
public import LeanPractice.PathOverlap.Frozen.Revised.WeakDisorder

public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def criticalInverseTemperature {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] : ℝ≥0∞ :=
  sSup {b : ℝ≥0∞ | ∃ (β : ℝ≥0)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν),
    b = (β : ℝ≥0∞) ∧ WeakDisorder hd ν β hExp
      (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) (fun j z => z j)}

end
end LeanPractice.PathOverlap
