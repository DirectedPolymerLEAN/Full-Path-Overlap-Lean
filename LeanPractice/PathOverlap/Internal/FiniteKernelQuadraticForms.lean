module

public import LeanPractice.PathOverlap.Internal.FiniteProbabilityKernels
import Mathlib.Tactic

/-! Finite-support inner products and translation-invariant quadratic forms. -/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section
variable {G : Type*} [AddCommGroup G]

@[expose] noncomputable def kernelReflect : FiniteKernel G →+* FiniteKernel G :=
  kernelMap (-AddMonoidHom.id G)

theorem kernelReflect_coeff (f : FiniteKernel G) (x : G) :
    (kernelReflect f).coeff x = f.coeff (-x) := by
  change (Finsupp.mapDomain (fun y : G => -y) f.coeff) x = f.coeff (-x)
  simpa only [neg_neg] using
    Finsupp.mapDomain_apply_of_injective (neg_injective : Function.Injective (fun y : G => -y))
      f.coeff (-x)

theorem kernelReflect_involutive (f : FiniteKernel G) : kernelReflect (kernelReflect f) = f := by
  ext x
  simp only [kernelReflect_coeff, neg_neg]

theorem kernelReflect_single (x : G) (r : ℝ) :
    kernelReflect (AddMonoidAlgebra.single x r) = AddMonoidAlgebra.single (-x) r :=
  kernelMap_single _ x r

theorem kernelReflect_smul (r : ℝ) (f : FiniteKernel G) :
    kernelReflect (r • f) = r • kernelReflect f := kernelMap_smul _ r f

theorem kernelMass_reflect (f : FiniteKernel G) : kernelMass (kernelReflect f) = kernelMass f :=
  kernelMass_kernelMap _ f

theorem kernelReflect_nonneg (f : FiniteKernel G) (hf : ∀ x, 0 ≤ f.coeff x) :
    ∀ x, 0 ≤ (kernelReflect f).coeff x := by
  intro x
  rw [kernelReflect_coeff]
  exact hf (-x)

@[expose] noncomputable def kernelPairing (f g : FiniteKernel G) : ℝ :=
  (f * kernelReflect g).coeff 0

theorem kernelPairing_eq_sum (f g : FiniteKernel G) :
    kernelPairing f g = f.coeff.sum (fun x r => r * g.coeff x) := by
  classical
  simp only [kernelPairing, AddMonoidAlgebra.coeff_mul_apply_left, kernelReflect_coeff,
    neg_add_rev, neg_neg, neg_zero, zero_add]

theorem kernelPairing_symm (f g : FiniteKernel G) : kernelPairing f g = kernelPairing g f := by
  unfold kernelPairing
  calc
    (f * kernelReflect g).coeff 0 = (kernelReflect (f * kernelReflect g)).coeff 0 := by
      rw [kernelReflect_coeff, neg_zero]
    _ = (g * kernelReflect f).coeff 0 := by
      rw [map_mul, kernelReflect_involutive, mul_comm]

theorem kernelPairing_add_left (f g h : FiniteKernel G) :
    kernelPairing (f + g) h = kernelPairing f h + kernelPairing g h := by
  simp only [kernelPairing, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem kernelPairing_add_right (f g h : FiniteKernel G) :
    kernelPairing f (g + h) = kernelPairing f g + kernelPairing f h := by
  simp only [kernelPairing, map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem kernelPairing_sub_left (f g h : FiniteKernel G) :
    kernelPairing (f - g) h = kernelPairing f h - kernelPairing g h := by
  simp only [kernelPairing, sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

theorem kernelPairing_sub_right (f g h : FiniteKernel G) :
    kernelPairing f (g - h) = kernelPairing f g - kernelPairing f h := by
  simp only [kernelPairing, map_sub, mul_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

theorem kernelPairing_mul_left (K f g : FiniteKernel G) :
    kernelPairing (K * f) g = kernelPairing f (kernelReflect K * g) := by
  unfold kernelPairing
  rw [map_mul, kernelReflect_involutive]
  congr 1
  ring

theorem kernelPairing_single_right (f : FiniteKernel G) (x : G) (r : ℝ) :
    kernelPairing f (AddMonoidAlgebra.single x r) = r * f.coeff x := by
  simp only [kernelPairing, kernelReflect_single, AddMonoidAlgebra.coeff_mul_single_apply,
    neg_neg, zero_add, mul_comm]

theorem kernelPairing_nonneg (f g : FiniteKernel G)
    (hf : ∀ x, 0 ≤ f.coeff x) (hg : ∀ x, 0 ≤ g.coeff x) : 0 ≤ kernelPairing f g :=
  finiteKernel_mul_nonneg f (kernelReflect g) hf (kernelReflect_nonneg g hg) 0

theorem kernelPairing_le_mass (f g : FiniteKernel G) (M : ℝ)
    (hf : ∀ x, f.coeff x ≤ M) (hg : ∀ x, 0 ≤ g.coeff x) :
    kernelPairing f g ≤ M * kernelMass g := by
  unfold kernelPairing
  simpa only [kernelMass_reflect] using
    finiteKernel_mul_le_mass f (kernelReflect g) M hf (kernelReflect_nonneg g hg) 0

@[expose] noncomputable def kernelEnergy (f : FiniteKernel G) : ℝ := kernelPairing f f

theorem kernelEnergy_nonneg (f : FiniteKernel G) : 0 ≤ kernelEnergy f := by
  rw [kernelEnergy, kernelPairing_eq_sum]
  exact Finset.sum_nonneg (fun x _ => mul_self_nonneg (f.coeff x))

theorem kernelEnergy_add (f g : FiniteKernel G) :
    kernelEnergy (f + g) = kernelEnergy f + 2 * kernelPairing f g + kernelEnergy g := by
  simp only [kernelEnergy, kernelPairing_add_left, kernelPairing_add_right]
  rw [kernelPairing_symm g f]
  ring

theorem kernelEnergy_sub (f g : FiniteKernel G) :
    kernelEnergy (f - g) = kernelEnergy f - 2 * kernelPairing f g + kernelEnergy g := by
  simp only [kernelEnergy, kernelPairing_sub_left, kernelPairing_sub_right]
  rw [kernelPairing_symm g f]
  ring

theorem kernelEnergy_add_le (f g : FiniteKernel G) :
    kernelEnergy (f + g) ≤ 2 * kernelEnergy f + 2 * kernelEnergy g := by
  have h := kernelEnergy_nonneg (f - g)
  rw [kernelEnergy_sub] at h
  rw [kernelEnergy_add]
  linarith only [h]

@[expose] noncomputable def kernelPotential (K f : FiniteKernel G) : ℝ := kernelPairing (K * f) f

theorem kernelPotential_nonneg (K f : FiniteKernel G)
    (hK : ∀ x, 0 ≤ K.coeff x) (hf : ∀ x, 0 ≤ f.coeff x) : 0 ≤ kernelPotential K f :=
  kernelPairing_nonneg (K * f) f (finiteKernel_mul_nonneg K f hK hf) hf

theorem kernelPotential_le_mass (K f : FiniteKernel G) (M : ℝ)
    (hK : ∀ x, 0 ≤ K.coeff x) (hf : ∀ x, 0 ≤ f.coeff x) (hfM : ∀ x, f.coeff x ≤ M) :
    kernelPotential K f ≤ kernelMass K * M * kernelMass f := by
  have h (x : G) : (K * f).coeff x ≤ M * kernelMass K := by
    rw [mul_comm K f]
    exact finiteKernel_mul_le_mass f K M hfM hK x
  exact (kernelPairing_le_mass (K * f) f (M * kernelMass K) h hf).trans_eq (by ring)

theorem kernelPotential_site_update (K f : FiniteKernel G)
    (hK : kernelReflect K = K) (x : G) (t : ℝ) :
    kernelPotential K (f + AddMonoidAlgebra.single x t) =
      kernelPotential K f + 2 * t * (K * f).coeff x + K.coeff 0 * t ^ 2 := by
  have hcross : kernelPairing (K * AddMonoidAlgebra.single x t) f =
      t * (K * f).coeff x := by
    rw [kernelPairing_mul_left, hK, kernelPairing_symm, kernelPairing_single_right]
  have hdiag : kernelPairing (K * AddMonoidAlgebra.single x t)
      (AddMonoidAlgebra.single x t) = K.coeff 0 * t ^ 2 := by
    rw [kernelPairing_single_right, AddMonoidAlgebra.coeff_mul_single_apply]
    simp only [add_neg_cancel]
    ring
  simp only [kernelPotential, mul_add, kernelPairing_add_left, kernelPairing_add_right]
  rw [kernelPairing_single_right, hcross, hdiag]
  ring

theorem kernelPotential_average (K μ f : FiniteKernel G) (hμ : kernelReflect μ = μ) :
    kernelPotential K (μ * f) = kernelPotential (μ ^ 2 * K) f := by
  unfold kernelPotential kernelPairing
  rw [map_mul, hμ]
  congr 1
  ring

theorem kernelPairing_smul_left (r : ℝ) (f g : FiniteKernel G) :
    kernelPairing (r • f) g = r * kernelPairing f g := by
  simp only [kernelPairing, smul_mul_assoc, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul]

theorem kernelPairing_smul_right (r : ℝ) (f g : FiniteKernel G) :
    kernelPairing f (r • g) = r * kernelPairing f g := by
  rw [kernelPairing_symm, kernelPairing_smul_left, kernelPairing_symm g f]

theorem kernelPairing_sum_left {ι : Type*} (s : Finset ι) (f : ι → FiniteKernel G)
    (g : FiniteKernel G) : kernelPairing (∑ i ∈ s, f i) g = ∑ i ∈ s, kernelPairing (f i) g := by
  classical
  simp only [kernelPairing, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

theorem kernelPairing_sum_right {ι : Type*} (s : Finset ι) (f : FiniteKernel G)
    (g : ι → FiniteKernel G) : kernelPairing f (∑ i ∈ s, g i) = ∑ i ∈ s, kernelPairing f (g i) := by
  rw [kernelPairing_symm, kernelPairing_sum_left]
  exact Finset.sum_congr rfl (fun i _ => kernelPairing_symm (g i) f)

theorem kernelEnergy_translate (x : G) (f : FiniteKernel G) :
    kernelEnergy (AddMonoidAlgebra.single x 1 * f) = kernelEnergy f := by
  unfold kernelEnergy kernelPairing
  rw [map_mul, kernelReflect_single]
  have h : (AddMonoidAlgebra.single x 1 * f) *
      (AddMonoidAlgebra.single (-x) 1 * kernelReflect f) = f * kernelReflect f := by
    calc
      _ = (AddMonoidAlgebra.single x 1 * AddMonoidAlgebra.single (-x) 1) *
          (f * kernelReflect f) := by ring
      _ = _ := by
        simp only [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
          ← AddMonoidAlgebra.one_def, one_mul]
  rw [h]

theorem kernelPairing_translate_le_energy (x : G) (f g : FiniteKernel G) :
    2 * kernelPairing (AddMonoidAlgebra.single x 1 * f) g ≤ kernelEnergy f + kernelEnergy g := by
  have h := kernelEnergy_nonneg (AddMonoidAlgebra.single x 1 * f - g)
  rw [kernelEnergy_sub, kernelEnergy_translate] at h
  linarith only [h]

theorem kernelPairing_single_mul_le_energy (x : G) (r : ℝ) (hr : 0 ≤ r)
    (f g : FiniteKernel G) :
    2 * kernelPairing (AddMonoidAlgebra.single x r * f) g ≤
      r * (kernelEnergy f + kernelEnergy g) := by
  have heq : (AddMonoidAlgebra.single x r : FiniteKernel G) =
      r • AddMonoidAlgebra.single x 1 := by
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [heq, smul_mul_assoc, kernelPairing_smul_left, ← mul_assoc, mul_comm 2 r, mul_assoc]
  exact mul_le_mul_of_nonneg_left (kernelPairing_translate_le_energy x f g) hr

theorem kernelPairing_convolution_le_energy (K f g : FiniteKernel G)
    (hK : ∀ x, 0 ≤ K.coeff x) :
    2 * kernelPairing (K * f) g ≤ kernelMass K * (kernelEnergy f + kernelEnergy g) := by
  classical
  have heq : kernelPairing (K * f) g =
      ∑ x ∈ K.coeff.support, kernelPairing (AddMonoidAlgebra.single x (K.coeff x) * f) g := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single K]
    simp only [Finsupp.sum, Finset.sum_mul, kernelPairing_sum_left]
  rw [heq, kernelMass_eq_sum]
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum (fun x _ => kernelPairing_single_mul_le_energy x (K.coeff x) (hK x) f g)

theorem kernelPotential_le_energy (K f : FiniteKernel G) (hK : ∀ x, 0 ≤ K.coeff x) :
    kernelPotential K f ≤ kernelMass K * kernelEnergy f := by
  have h := kernelPairing_convolution_le_energy K f f hK
  change 2 * kernelPotential K f ≤ _ at h
  nlinarith only [h]

theorem kernelPairing_mono_left (f g h : FiniteKernel G)
    (hfg : ∀ x, f.coeff x ≤ g.coeff x) (hh : ∀ x, 0 ≤ h.coeff x) :
    kernelPairing f h ≤ kernelPairing g h := by
  have hnonneg (x : G) : 0 ≤ (g - f).coeff x := sub_nonneg.mpr (hfg x)
  have hdiff := kernelPairing_nonneg (g - f) h hnonneg hh
  rw [kernelPairing_sub_left] at hdiff
  linarith only [hdiff]

theorem finiteKernel_mul_mono_left (K f g : FiniteKernel G)
    (hK : ∀ x, 0 ≤ K.coeff x) (hfg : ∀ x, f.coeff x ≤ g.coeff x) (x : G) :
    (K * f).coeff x ≤ (K * g).coeff x := by
  classical
  rw [AddMonoidAlgebra.coeff_mul_apply_left, AddMonoidAlgebra.coeff_mul_apply_left]
  exact Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hfg _) (hK y))


theorem kernelPotential_one (f : FiniteKernel G) : kernelPotential 1 f = kernelEnergy f := by
  simp only [kernelPotential, one_mul, kernelEnergy]

theorem kernelPotential_add_left (K L f : FiniteKernel G) :
    kernelPotential (K + L) f = kernelPotential K f + kernelPotential L f := by
  simp only [kernelPotential, add_mul, kernelPairing_add_left]

theorem kernelPotential_sub_left (K L f : FiniteKernel G) :
    kernelPotential (K - L) f = kernelPotential K f - kernelPotential L f := by
  simp only [kernelPotential, sub_mul, kernelPairing_sub_left]

theorem kernelPotential_sum_left {ι : Type*} (s : Finset ι) (K : ι → FiniteKernel G)
    (f : FiniteKernel G) : kernelPotential (∑ i ∈ s, K i) f = ∑ i ∈ s, kernelPotential (K i) f := by
  classical
  simp only [kernelPotential, Finset.sum_mul, kernelPairing_sum_left]

theorem kernelPotential_square (μ f : FiniteKernel G) (hμ : kernelReflect μ = μ) :
    kernelPotential (μ ^ 2) f = kernelEnergy (μ * f) := by
  have h := kernelPotential_average 1 μ f hμ
  simpa only [kernelPotential_one, mul_one] using h.symm


end
end LeanPractice.PathOverlap.Internal
