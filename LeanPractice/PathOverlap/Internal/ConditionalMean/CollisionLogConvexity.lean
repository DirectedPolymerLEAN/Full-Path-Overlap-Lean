module

public import LeanPractice.PathOverlap.Internal.FiniteKernelQuadraticForms
public import LeanPractice.PathOverlap.Internal.FiniteWalkGreenPotential
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
The actual simple-walk collision probabilities satisfy the discrete
log-convexity inequality, including the zero-time endpoint. The proof uses
Cauchy--Schwarz for finite coefficient sums and symmetry of the walk kernel.
-/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

/-- Cauchy--Schwarz for the existing finite-kernel pairing. No sign or mass
assumption is needed on either kernel. -/
theorem kernelPairing_sq_le_kernelEnergy_mul {G : Type*} [AddCommGroup G]
    (f g : FiniteKernel G) :
    kernelPairing f g ^ 2 ≤ kernelEnergy f * kernelEnergy g := by
  classical
  let s := f.coeff.support ∪ g.coeff.support
  have hsum (a b : FiniteKernel G) (ha : a.coeff.support ⊆ s) :
      kernelPairing a b = ∑ x ∈ s, a.coeff x * b.coeff x := by
    rw [kernelPairing_eq_sum]
    exact Finsupp.sum_of_support_subset a.coeff ha _ (fun _ _ => zero_mul _)
  have hf : f.coeff.support ⊆ s := Finset.subset_union_left
  have hg : g.coeff.support ⊆ s := Finset.subset_union_right
  rw [hsum f g hf]
  change _ ≤ kernelPairing f f * kernelPairing g g
  rw [hsum f f hf, hsum g g hg]
  simpa only [pow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq s (fun x => f.coeff x) (fun x => g.coeff x)

/-- Reflection symmetry turns the pairing of two actual walk kernels into
the coefficient at zero after the combined number of steps. -/
theorem kernelPairing_simpleWalkKernel_powers {d : ℕ} (hd : 0 < d) (m n : ℕ) :
    kernelPairing (simpleWalkKernel hd ^ m) (simpleWalkKernel hd ^ n) =
      (simpleWalkKernel hd ^ (m + n)).coeff 0 := by
  rw [kernelPairing, map_pow, kernelReflect_simpleWalkKernel, ← pow_add]

/-- The energy of the actual `n`-step walk kernel is the collision probability
of two independent `n`-step walks. -/
theorem kernelEnergy_simpleWalkKernel_pow {d : ℕ} (hd : 0 < d) (n : ℕ) :
    kernelEnergy (simpleWalkKernel hd ^ n) = walkCollisionProbability hd n := by
  change kernelPairing (simpleWalkKernel hd ^ n) (simpleWalkKernel hd ^ n) = _
  rw [kernelPairing_simpleWalkKernel_powers, walkCollisionProbability_eq_return_coeff,
    show n + n = 2 * n by omega]

/-- Discrete log-convexity of the literal collision probabilities, for every
positive dimension and every natural-number index. -/
theorem walkCollisionProbability_logConvex {d : ℕ} (hd : 0 < d) (n : ℕ) :
    walkCollisionProbability hd (n + 1) ^ 2 ≤
      walkCollisionProbability hd n * walkCollisionProbability hd (n + 2) := by
  have hcross :
      kernelPairing (simpleWalkKernel hd ^ n) (simpleWalkKernel hd ^ (n + 2)) =
        walkCollisionProbability hd (n + 1) := by
    rw [kernelPairing_simpleWalkKernel_powers, walkCollisionProbability_eq_return_coeff,
      show n + (n + 2) = 2 * (n + 1) by omega]
  have h := kernelPairing_sq_le_kernelEnergy_mul
    (simpleWalkKernel hd ^ n) (simpleWalkKernel hd ^ (n + 2))
  rw [hcross, kernelEnergy_simpleWalkKernel_pow, kernelEnergy_simpleWalkKernel_pow] at h
  exact h

end
end LeanPractice.PathOverlap.Internal
