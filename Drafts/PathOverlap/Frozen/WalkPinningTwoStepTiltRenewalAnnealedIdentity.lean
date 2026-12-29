-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Drafts.PathOverlap.Providers.WalkPinningTwoStepTiltRenewalAnnealedIdentity
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltRenewalKernel
public import LeanPractice.PathOverlap.WalkPinningCoarseGraining

open scoped BigOperators Classical ENNReal
namespace LeanPractice.PathOverlap
public section

theorem walk_pinning_two_step_tilt_renewal_annealed_identity :
    ∀ {d : ℕ}
    (hd : 0 < d) (hd4 : 4 ≤ d)
    (t : ℝ) (ht : 0 < t) (htd : t < (2 * (d : ℝ))⁻¹)
    (z : ℝ) (hz : 1 < z) (N : ℕ) (hN : 0 < N),
    walkPinningTwoStepTiltExpectation hd t ht.le htd
      (fun s : WalkSteps d N =>
        walkPinningRenewalConstrainedPartitionFunction hd (Nat.le_trans (Nat.le_succ 3) hd4) z s) =
      ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
        if A.sup (fun k => k.val) = N then
          ∏ k ∈ A,
            (z / (walkCollisionGreenFunction hd).toReal) *
              (if Even (walkPinningPreviousMarkedTime A k).val then
                (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht.le htd).toReal
              else
                (walkPinningTwoStepTiltOddStartGreenFunction hd t ht.le htd).toReal) *
              walkPinningTwoStepTiltRenewalKernel hd (Nat.le_trans (Nat.le_succ 3) hd4) t ht.le htd
                (walkPinningPreviousMarkedTime A k).val k.val
                (Internal.walkPinningPreviousMarkedTime_lt A k)
        else 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.walk_pinning_two_step_tilt_renewal_annealed_identity
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
