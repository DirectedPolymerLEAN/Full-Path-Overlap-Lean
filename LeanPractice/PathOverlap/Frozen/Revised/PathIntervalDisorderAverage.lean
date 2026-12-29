module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import Drafts.PathOverlap.Frozen.FreeEnergyRightDerivatives
public import Mathlib.Topology.Order.LeftRightNhds
import LeanPractice.PathOverlap.Internal.TemperatureInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap

@[expose] public section

noncomputable def pathIntervalDisorderAverage {d N : ℕ} (hd : 0 < d)
    (ω : ℕ+ × LatticeSite d → ℝ)
    (a b : ℕ) (ha : 1 ≤ a) (_hab : a ≤ b) (hb : b ≤ N)
    (s : WalkSteps d N) : ℝ :=
  (∑ k : ↥(Finset.Icc a b),
    ω ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (ha.trans (Finset.mem_Icc.mp k.property).1)⟩ : ℕ+),
      walkPositionAt hd s k.val ((Finset.mem_Icc.mp k.property).2.trans hb))) /
    ((Finset.Icc a b).card : ℝ)

end

end LeanPractice.PathOverlap
