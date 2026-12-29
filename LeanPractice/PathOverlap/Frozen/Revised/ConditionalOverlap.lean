module

public import LeanPractice.PathOverlap.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs

public import LeanPractice.PathOverlap.Frozen.Revised.PolymerVisitProbability

open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace LeanPractice.PathOverlap

@[expose] public section

/-- Conditional overlap on the manuscript interval [a,b]. -/
noncomputable def conditionalOverlap {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (a b : ℕ) (ha : 1 ≤ a)
    (_hab : a ≤ b) (hb : b ≤ N) (s : WalkSteps d N) : ℝ :=
  (∑ k : ↥(Finset.Icc a b),
    polymerVisitProbability hd β ω k.val
      ⟨ha.trans (Finset.mem_Icc.mp k.property).1,
        (Finset.mem_Icc.mp k.property).2.trans hb⟩
      (walkPositionAt hd s k.val ((Finset.mem_Icc.mp k.property).2.trans hb))) /
    ((Finset.Icc a b).card : ℝ)

end

end LeanPractice.PathOverlap
