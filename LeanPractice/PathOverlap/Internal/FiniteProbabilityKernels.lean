module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Tactic

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

abbrev FiniteKernel (G : Type*) := AddMonoidAlgebra ℝ G

variable {G : Type*} [AddCommGroup G]

@[expose] noncomputable def kernelMass : FiniteKernel G →+* ℝ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℝ) (1 : Multiplicative G →* ℝ)
    (fun _ _ => Commute.all _ _)

theorem kernelMass_single (x : G) (a : ℝ) :
    kernelMass (AddMonoidAlgebra.single x a) = a := by
  simp only [kernelMass, AddMonoidAlgebra.liftNCRingHom_single, RingHom.id_apply,
    MonoidHom.one_apply, mul_one]

theorem kernelMass_eq_sum (f : FiniteKernel G) :
    kernelMass f = f.coeff.sum (fun _ a => a) := by
  have h := congrArg (fun z : FiniteKernel G => kernelMass z)
    (AddMonoidAlgebra.sum_coeff_single f)
  simpa only [Finsupp.sum, map_sum, kernelMass_single] using h.symm

theorem kernelMass_smul (r : ℝ) (f : FiniteKernel G) :
    kernelMass (r • f) = r * kernelMass f := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  simp only [Finsupp.sum, Finset.smul_sum, map_sum, AddMonoidAlgebra.smul_single,
    smul_eq_mul, kernelMass_single]
  rw [kernelMass_eq_sum]
  simp only [Finsupp.sum, Finset.mul_sum]

omit [AddCommGroup G] in
theorem finiteKernel_single_nonneg (x : G) {a : ℝ} (ha : 0 ≤ a) :
    ∀ y, 0 ≤ (AddMonoidAlgebra.single x a : FiniteKernel G).coeff y := by
  intro y
  classical
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact ha
  · exact le_rfl

theorem finiteKernel_one_nonneg : ∀ x : G, 0 ≤ (1 : FiniteKernel G).coeff x := by
  simpa only [AddMonoidAlgebra.one_def] using
    finiteKernel_single_nonneg (0 : G) (by norm_num : 0 ≤ (1 : ℝ))

theorem finiteKernel_add_nonneg (f g : FiniteKernel G)
    (hf : ∀ x, 0 ≤ f.coeff x) (hg : ∀ x, 0 ≤ g.coeff x) :
    ∀ x, 0 ≤ (f + g).coeff x := by
  intro x
  exact add_nonneg (hf x) (hg x)

theorem finiteKernel_smul_nonneg (r : ℝ) (hr : 0 ≤ r) (f : FiniteKernel G)
    (hf : ∀ x, 0 ≤ f.coeff x) : ∀ x, 0 ≤ (r • f).coeff x := by
  intro x
  exact mul_nonneg hr (hf x)

theorem finiteKernel_mul_nonneg (f g : FiniteKernel G)
    (hf : ∀ x, 0 ≤ f.coeff x) (hg : ∀ x, 0 ≤ g.coeff x) :
    ∀ x, 0 ≤ (f * g).coeff x := by
  intro x
  classical
  rw [AddMonoidAlgebra.coeff_mul_apply_right]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (hf _) (hg y)

theorem finiteKernel_pow_nonneg (f : FiniteKernel G) (hf : ∀ x, 0 ≤ f.coeff x) (n : ℕ) :
    ∀ x, 0 ≤ (f ^ n).coeff x := by
  induction n with
  | zero => simpa only [pow_zero] using (finiteKernel_one_nonneg (G := G))
  | succ n ih =>
    simpa only [pow_succ] using finiteKernel_mul_nonneg (f ^ n) f ih hf

omit [AddCommGroup G] in
theorem finiteKernel_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → FiniteKernel G)
    (hf : ∀ i ∈ s, ∀ x, 0 ≤ (f i).coeff x) :
    ∀ x, 0 ≤ (∑ i ∈ s, f i).coeff x := by
  intro x
  classical
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun i hi => hf i hi x

theorem finiteKernel_mul_le_mass (f g : FiniteKernel G) (M : ℝ)
    (hf : ∀ x, f.coeff x ≤ M) (hg : ∀ x, 0 ≤ g.coeff x) (x : G) :
    (f * g).coeff x ≤ M * kernelMass g := by
  classical
  rw [AddMonoidAlgebra.coeff_mul_apply_right, kernelMass_eq_sum]
  simp only [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hf _) (hg y)

omit [AddCommGroup G] in
theorem finiteKernel_coeff_sum_single_le {ι : Type*} [Fintype ι]
    (v : ι → G) (hv : Function.Injective v) (a : ι → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ i, a i ≤ M) (x : G) :
    (∑ i : ι, AddMonoidAlgebra.single (v i) (a i)).coeff x ≤ M := by
  classical
  by_cases hx : ∃ i, v i = x
  · obtain ⟨i, rfl⟩ := hx
    have heq : (∑ j : ι, AddMonoidAlgebra.single (v j) (a j)).coeff (v i) = a i := by
      simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hv.eq_iff]
    rw [heq]
    exact ha i
  · have hne (i : ι) : v i ≠ x := fun h => hx ⟨i, h⟩
    have hz : (∑ j : ι, AddMonoidAlgebra.single (v j) (a j)).coeff x = 0 := by
      simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, hne]
    rw [hz]
    exact hM

theorem finiteKernel_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → FiniteKernel G)
    (hf : ∀ i ∈ s, ∀ x, 0 ≤ (f i).coeff x) :
    ∀ x, 0 ≤ (∏ i ∈ s, f i).coeff x := by
  exact Finset.prod_induction f (fun a : FiniteKernel G => ∀ x, 0 ≤ a.coeff x)
    (fun a b ha hb => finiteKernel_mul_nonneg a b ha hb)
    finiteKernel_one_nonneg hf

variable {H : Type*} [AddCommGroup H]

@[expose] noncomputable def kernelMap (φ : G →+ H) : FiniteKernel G →+* FiniteKernel H :=
  AddMonoidAlgebra.mapDomainRingHom ℝ φ

theorem kernelMap_single (φ : G →+ H) (x : G) (a : ℝ) :
    kernelMap φ (AddMonoidAlgebra.single x a) = AddMonoidAlgebra.single (φ x) a := by
  exact AddMonoidAlgebra.mapDomain_single

theorem kernelMap_coeff (φ : G →+ H) (f : FiniteKernel G) :
    (kernelMap φ f).coeff = Finsupp.mapDomain φ f.coeff := rfl

theorem kernelMap_smul (φ : G →+ H) (r : ℝ) (f : FiniteKernel G) :
    kernelMap φ (r • f) = r • kernelMap φ f := by
  apply AddMonoidAlgebra.coeff_injective
  change Finsupp.mapDomain φ (r • f.coeff) = r • Finsupp.mapDomain φ f.coeff
  exact Finsupp.mapDomain_smul r f.coeff

theorem kernelMass_kernelMap (φ : G →+ H) (f : FiniteKernel G) :
    kernelMass (kernelMap φ f) = kernelMass f := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  simp only [Finsupp.sum, map_sum, kernelMap_single, kernelMass_single]
  exact (kernelMass_eq_sum f).symm

theorem kernelMap_nonneg (φ : G →+ H) (hφ : Function.Injective φ)
    (f : FiniteKernel G) (hf : ∀ x, 0 ≤ f.coeff x) :
    ∀ y, 0 ≤ (kernelMap φ f).coeff y := by
  intro y
  rw [kernelMap_coeff]
  by_cases hy : y ∈ Set.range φ
  · obtain ⟨x, rfl⟩ := hy
    rw [Finsupp.mapDomain_apply_of_injective hφ]
    exact hf x
  · rw [Finsupp.mapDomain_of_notMem_range f.coeff y hy]

theorem kernelMap_le (φ : G →+ H) (hφ : Function.Injective φ)
    (f : FiniteKernel G) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ x, f.coeff x ≤ M) (y : H) :
    (kernelMap φ f).coeff y ≤ M := by
  rw [kernelMap_coeff]
  by_cases hy : y ∈ Set.range φ
  · obtain ⟨x, rfl⟩ := hy
    rw [Finsupp.mapDomain_apply_of_injective hφ]
    exact hf x
  · rw [Finsupp.mapDomain_of_notMem_range f.coeff y hy]
    exact hM

end
end LeanPractice.PathOverlap.Internal
