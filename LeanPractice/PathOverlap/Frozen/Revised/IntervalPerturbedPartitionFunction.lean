module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import Drafts.PathOverlap.Frozen.FreeEnergyRightDerivatives
public import Mathlib.Topology.Order.LeftRightNhds
import LeanPractice.PathOverlap.Internal.TemperatureInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap

@[expose] public section

noncomputable def intervalPerturbedPartitionFunction {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
    (a b : ℕ) (ha : 1 ≤ a) (_hab : a ≤ b) (hb : b ≤ N) (t : ℝ) : ℝ :=
  (∑ s : WalkSteps d N,
    Real.exp ((β : ℝ) * ∑ k : ↥(Finset.Icc (1 : ℕ) N),
        ω ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
              (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)
      + t * ∑ k : ↥(Finset.Icc a b),
        ω ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
              (ha.trans (Finset.mem_Icc.mp k.property).1)⟩ : ℕ+),
          walkPositionAt hd s k.val ((Finset.mem_Icc.mp k.property).2.trans hb)))) /
    (2 * (d : ℝ)) ^ N

end

end LeanPractice.PathOverlap
