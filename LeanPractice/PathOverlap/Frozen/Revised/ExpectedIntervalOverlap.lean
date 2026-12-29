module

public import LeanPractice.PathOverlap.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs

public import LeanPractice.PathOverlap.Frozen.Revised.PolymerVisitProbability

open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace LeanPractice.PathOverlap

@[expose] public section

/-- Mean two-path overlap on the manuscript interval [a,b]. -/
noncomputable def expectedIntervalOverlap {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (a b : ℕ) (ha : 1 ≤ a)
    (_hab : a ≤ b) (hb : b ≤ N) : ℝ :=
  (∑ k : ↥(Finset.Icc a b),
    ∑ x ∈ Finset.univ.image (fun s : WalkSteps d N =>
        walkPositionAt hd s k.val ((Finset.mem_Icc.mp k.property).2.trans hb)),
      (polymerVisitProbability hd β ω k.val
        ⟨ha.trans (Finset.mem_Icc.mp k.property).1,
          (Finset.mem_Icc.mp k.property).2.trans hb⟩ x) ^ 2) /
    ((Finset.Icc a b).card : ℝ)

end

end LeanPractice.PathOverlap
