-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalBlockProbability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Interval
import Drafts.PathOverlap.Providers.WalkPinningThreeDimensionalRenewalBlockSpacingBound

open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap
public section

theorem walk_pinning_three_dimensional_renewal_block_spacing_bound : (
∃ C2 : ℝ, 0 < C2 ∧ ∃ L0 : ℕ+,
  ∀ L : ℕ+, L0 ≤ L → ∃ C1 : ℝ, 0 < C1 ∧
    ∀ (m : ℕ+) (I : Finset ℕ+), I ⊆ Finset.Icc (1 : ℕ+) m →
      walkPinningRenewalBlockProbability (d := 3) (by decide) (by decide)
        (m.val * L.val) L I ≤
        C1 * C2 ^ I.card *
          ∏ j ∈ I,
            Real.rpow
              (((j.val - (I.filter (fun i => i < j)).sup (fun i => i.val) : ℕ) : ℝ))
              (-(7 / 5 : ℝ))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.walk_pinning_three_dimensional_renewal_block_spacing_bound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
