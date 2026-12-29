module

public import LeanPractice.PathOverlap.Internal.FiniteWalkKernels
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltPairFactor

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

/-- Endpoint weights of one actual modified pair, as a finite algebraic kernel. -/
@[expose] noncomputable def twoStepTiltPairKernel {d : ℕ} (_hd : 0 < d) (t : ℝ) :
    FiniteKernel (LatticeSite d) :=
  ∑ a : Fin d × Bool, ∑ b : Fin d × Bool,
    AddMonoidAlgebra.single (stepDisplacement a + stepDisplacement b)
      (((2 * (d : ℝ))⁻¹) ^ 2 * walkPinningTwoStepTiltPairFactor t a b)

/-- Difference-walk endpoint kernel over one pair of times. -/
@[expose] noncomputable def twoStepTiltBlockKernel {d : ℕ} (hd : 0 < d) (t : ℝ) :
    FiniteKernel (LatticeSite d) :=
  simpleWalkKernel hd ^ 2 * twoStepTiltPairKernel hd t

end
end LeanPractice.PathOverlap.Internal
