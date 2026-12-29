module

public import LeanPractice.PathOverlap.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs

public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt

open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace LeanPractice.PathOverlap

@[expose] public section

/-- The Gibbs weight, using disorder at manuscript times 1 through N. -/
noncomputable def polymerPathWeight {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) : ℝ :=
  Real.exp ((β : ℝ) * ∑ k : ↥(Finset.Icc (1 : ℕ) N),
    ω ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
      walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))

end

end LeanPractice.PathOverlap
