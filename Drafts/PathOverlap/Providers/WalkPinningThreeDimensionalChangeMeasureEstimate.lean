module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.ChangeWeight
public import LeanPractice.PathOverlap.Frozen.WalkPinning.CoarsePartitionFunction
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalBlockProbability
public import Mathlib.Data.PNat.Interval
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.SuppressionAssembly

open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap.Providers
public section

theorem walk_pinning_three_dimensional_change_measure_estimate : (
∀ (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (η : ℝ), 0 < η →
  ∃ L0 : ℕ+, ∀ L : ℕ+, L0 ≤ L →
    ∃ K : ℝ, 0 < K ∧
      ∀ (m : ℕ+) (I : Finset ℕ+) (hI : I ⊆ Finset.Icc (1 : ℕ+) m),
        m ∈ I →
          (∑ s : WalkSteps 3 (m.val * L.val),
            walkPinningChangeWeight (d := 3) (by decide) L K γ hγ hγ1 s I
              (fun k hk => Nat.mul_le_mul_right L.val
                (show k.val ≤ m.val from (Finset.mem_Icc.mp (hI hk)).2)) *
            walkPinningCoarsePartitionFunction (d := 3) (by decide) (by decide)
              (1 + (L.val : ℝ)⁻¹) L s I) /
            (2 * (3 : ℝ)) ^ (m.val * L.val) ≤
          η ^ I.card *
            walkPinningRenewalBlockProbability (d := 3) (by decide) (by decide)
              (m.val * L.val) L I
) :=
by exact LeanPractice.PathOverlap.Internal.ChangeMeasure.three_dimensional_change_measure_estimate

end
end LeanPractice.PathOverlap.Providers
