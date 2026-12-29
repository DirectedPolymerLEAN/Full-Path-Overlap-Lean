module

public import LeanPractice.PathOverlap.Internal.FiniteWalkGreenPotential
import Mathlib.Tactic

/-! Deterministic estimates for revealing finitely many coordinates.

The natural index of the telescoping statement counts already revealed sites.
Zero denotes the initial profile; this is not the physical disorder time.
-/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section
variable {G : Type*} [AddCommGroup G]

theorem kernelMass_nonneg (K : FiniteKernel G) (hK : ∀ x, 0 ≤ K.coeff x) : 0 ≤ kernelMass K := by
  rw [kernelMass_eq_sum]
  exact Finset.sum_nonneg (fun x _ => hK x)

theorem kernelPairing_eq_sum_of_support_subset (f g : FiniteKernel G) (s : Finset G)
    (hs : f.coeff.support ⊆ s) :
    kernelPairing g f = ∑ x ∈ s, f.coeff x * g.coeff x := by
  rw [kernelPairing_symm, kernelPairing_eq_sum]
  exact Finsupp.sum_of_support_subset f.coeff hs _ (fun x _ => zero_mul _)

theorem kernelEnergy_eq_sum_of_support_subset (f : FiniteKernel G) (s : Finset G)
    (hs : f.coeff.support ⊆ s) : kernelEnergy f = ∑ x ∈ s, f.coeff x ^ 2 := by
  change kernelPairing f f = _
  rw [kernelPairing_eq_sum_of_support_subset f f s hs]
  exact Finset.sum_congr rfl (fun x _ => (pow_two (f.coeff x)).symm)

theorem revealCoefficient_nonneg (K a z : FiniteKernel G) (x : G)
    (hK : ∀ y, 0 ≤ K.coeff y) (ha : ∀ y, 0 ≤ a.coeff y) (hz : ∀ y, 0 ≤ z.coeff y) :
    0 ≤ a.coeff x * (K * z).coeff x :=
  mul_nonneg (ha x) (finiteKernel_mul_nonneg K z hK hz x)

theorem revealCoefficient_sum_le_pairing (K a w : FiniteKernel G) (s : Finset G)
    (z : G → FiniteKernel G) (hK : ∀ y, 0 ≤ K.coeff y) (ha : ∀ y, 0 ≤ a.coeff y)
    (hs : a.coeff.support ⊆ s)
    (hz : ∀ x ∈ s, ∀ y, (z x).coeff y ≤ (a + w).coeff y) :
    (∑ x ∈ s, a.coeff x * (K * z x).coeff x) ≤ kernelPairing (K * (a + w)) a := by
  rw [kernelPairing_eq_sum_of_support_subset a (K * (a + w)) s hs]
  exact Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left
    (finiteKernel_mul_mono_left K (z x) (a + w) hK (hz x hx) x) (ha x))

theorem revealCoefficient_sum_le_energy (K a δ : FiniteKernel G) (s : Finset G)
    (z : G → FiniteKernel G) (hK : ∀ y, 0 ≤ K.coeff y) (ha : ∀ y, 0 ≤ a.coeff y)
    (hs : a.coeff.support ⊆ s)
    (hz : ∀ x ∈ s, ∀ y, (z x).coeff y ≤ (a + (a + δ)).coeff y) :
    (∑ x ∈ s, a.coeff x * (K * z x).coeff x) ≤
      kernelMass K * (4 * kernelEnergy a + kernelEnergy δ) := by
  have hb := revealCoefficient_sum_le_pairing K a (a + δ) s z hK ha hs hz
  have hsplit : kernelPairing (K * (a + (a + δ))) a =
      kernelPotential K a + kernelPairing (K * (a + δ)) a := by
    rw [mul_add, kernelPairing_add_left]
    rfl
  rw [hsplit] at hb
  have h₁ := kernelPotential_le_energy K a hK
  have h₂ := kernelPairing_convolution_le_energy K (a + δ) a hK
  have hm := kernelMass_nonneg K hK
  have h₃ := mul_le_mul_of_nonneg_left (kernelEnergy_add_le a δ) hm
  have h₄ := mul_nonneg hm (kernelEnergy_nonneg a)
  nlinarith only [hb, h₁, h₂, h₃, h₄]

theorem kernelPotential_reveal_sum (K : FiniteKernel G) (hK : kernelReflect K = K)
    (z : ℕ → FiniteKernel G) (x : ℕ → G) (t : ℕ → ℝ) (m : ℕ)
    (hupdate : ∀ i < m, z (i + 1) = z i + AddMonoidAlgebra.single (x i) (t i)) :
    kernelPotential K (z m) - kernelPotential K (z 0) =
      2 * (∑ i ∈ Finset.range m, t i * (K * z i).coeff (x i)) +
        K.coeff 0 * (∑ i ∈ Finset.range m, t i ^ 2) := by
  have ht (n : ℕ) : kernelPotential K (z n) - kernelPotential K (z 0) =
      ∑ i ∈ Finset.range n, (kernelPotential K (z (i + 1)) - kernelPotential K (z i)) := by
    induction n with
    | zero => simp only [sub_self, Finset.range_zero, Finset.sum_empty]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring
  rw [ht m, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hupdate i (Finset.mem_range.mp hi), kernelPotential_site_update K (z i) hK]
  ring

end
end LeanPractice.PathOverlap.Internal
