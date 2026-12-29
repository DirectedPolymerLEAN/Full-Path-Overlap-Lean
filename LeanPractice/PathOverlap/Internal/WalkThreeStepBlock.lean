module

public import LeanPractice.PathOverlap.Internal.ThreeCoordinateWalk
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

@[expose] def threeCoordinateEmbedding {d : ℕ} (_hd : 3 ≤ d) :
    LatticeSite 3 →+ LatticeSite d where
  toFun v j := if h : (j : ℕ) < 3 then v ⟨j, h⟩ else 0
  map_zero' := by ext j; split_ifs <;> rfl
  map_add' v w := by
    ext j
    change (if h : (j : ℕ) < 3 then (v + w) ⟨j, h⟩ else 0) =
      (if h : (j : ℕ) < 3 then v ⟨j, h⟩ else 0) +
      (if h : (j : ℕ) < 3 then w ⟨j, h⟩ else 0)
    by_cases hj : (j : ℕ) < 3 <;> simp only [hj, dite_true, dite_false, Pi.add_apply, add_zero]

theorem threeCoordinateEmbedding_apply {d : ℕ} (hd : 3 ≤ d) (v : LatticeSite 3) (j : Fin d) :
    threeCoordinateEmbedding hd v j = if h : (j : ℕ) < 3 then v ⟨j, h⟩ else 0 := rfl

theorem threeCoordinateEmbedding_injective {d : ℕ} (hd : 3 ≤ d) :
    Function.Injective (threeCoordinateEmbedding hd) := by
  intro v w h
  funext i
  have hi := congrFun h (Fin.castLE hd i)
  simpa only [threeCoordinateEmbedding_apply, Fin.val_castLE, i.is_lt, dite_true] using hi

theorem threeCoordinateEmbedding_single {d : ℕ} (hd : 3 ≤ d) (i : Fin 3) (z : ℤ) :
    threeCoordinateEmbedding hd (Pi.single i z) = Pi.single (Fin.castLE hd i) z := by
  ext j
  rw [threeCoordinateEmbedding_apply]
  by_cases hj : (j : ℕ) < 3
  · rw [dite_eq_left hj]
    simp only [Pi.single_apply]
    have he : (⟨(j : ℕ), hj⟩ : Fin 3) = i ↔ j = Fin.castLE hd i := by
      constructor
      · intro h
        exact Fin.ext (congrArg (fun a : Fin 3 => a.val) h)
      · intro h
        exact Fin.ext (congrArg (fun a : Fin d => a.val) h)
    simp only [he]
  · rw [dite_eq_right hj]
    have hne : j ≠ Fin.castLE hd i := by
      intro h
      apply hj
      simpa only [h, Fin.val_castLE] using i.is_lt
    simp only [Pi.single_apply, hne, ite_false]

theorem kernelMap_axisKernel {d : ℕ} (hd : 3 ≤ d) (i : Fin 3) :
    kernelMap (threeCoordinateEmbedding hd) (axisKernel i) = axisKernel (Fin.castLE hd i) := by
  simp only [axisKernel, kernelMap_smul, map_add, kernelMap_single,
    threeCoordinateEmbedding_single]

@[expose] noncomputable def embeddedThreeCoordinateKernel {d : ℕ} (hd : 3 ≤ d) :
    FiniteKernel (LatticeSite d) :=
  kernelMap (threeCoordinateEmbedding hd) threeCoordinateKernel

theorem embeddedThreeCoordinateKernel_nonneg {d : ℕ} (hd : 3 ≤ d) :
    ∀ x, 0 ≤ (embeddedThreeCoordinateKernel hd).coeff x :=
  kernelMap_nonneg _ (threeCoordinateEmbedding_injective hd) _ threeCoordinateKernel_nonneg

theorem embeddedThreeCoordinateKernel_mass {d : ℕ} (hd : 3 ≤ d) :
    kernelMass (embeddedThreeCoordinateKernel hd) = 1 := by
  rw [embeddedThreeCoordinateKernel, kernelMass_kernelMap, threeCoordinateKernel_mass]

theorem embeddedThreeCoordinateKernel_eq_prod {d : ℕ} (hd : 3 ≤ d) :
    embeddedThreeCoordinateKernel hd = ∏ i : Fin 3, axisKernel (Fin.castLE hd i) := by
  simp only [embeddedThreeCoordinateKernel, threeCoordinateKernel, map_prod, kernelMap_axisKernel]

theorem embeddedThreeCoordinateKernel_pow_le {d : ℕ} (hd : 3 ≤ d) (n : ℕ) (x : LatticeSite d) :
    (embeddedThreeCoordinateKernel hd ^ n).coeff x ≤ normalizedCentralBinomial (n / 2) ^ 3 := by
  rw [embeddedThreeCoordinateKernel, ← map_pow]
  exact kernelMap_le _ (threeCoordinateEmbedding_injective hd) _ _
    (pow_nonneg (normalizedCentralBinomial_nonneg (n / 2)) 3)
    (threeCoordinateKernel_pow_le n) x

theorem sum_axis_triples_ge {d : ℕ} (hd : 3 ≤ d) (x : LatticeSite d) :
    6 * (embeddedThreeCoordinateKernel hd).coeff x ≤
      (∑ w : Fin 3 → Fin d, ∏ j : Fin 3, axisKernel (w j)).coeff x := by
  classical
  let e (π : Equiv.Perm (Fin 3)) : Fin 3 → Fin d := fun j => Fin.castLE hd (π j)
  have he : Function.Injective e := by
    intro π σ h
    apply Equiv.ext
    intro j
    apply Fin.ext
    exact congrArg (fun a : Fin d => a.val) (congrFun h j)
  have hp (π : Equiv.Perm (Fin 3)) :
      (∏ j : Fin 3, axisKernel (e π j)) = embeddedThreeCoordinateKernel hd := by
    rw [embeddedThreeCoordinateKernel_eq_prod]
    exact Equiv.prod_comp π (fun j : Fin 3 => axisKernel (Fin.castLE hd j))
  have hs : (∑ _π : Equiv.Perm (Fin 3), (embeddedThreeCoordinateKernel hd).coeff x) ≤
      ∑ w : Fin 3 → Fin d, (∏ j : Fin 3, axisKernel (w j)).coeff x := by
    apply Finset.sum_le_sum_of_injOn e (he.injOn) (Finset.subset_univ _)
    · intro π _
      exact (congrArg (fun f : FiniteKernel (LatticeSite d) => f.coeff x) (hp π)).symm.le
    · intro w _ _
      exact finiteKernel_prod_nonneg Finset.univ (fun j => axisKernel (w j))
        (fun j _ => axisKernel_nonneg (w j)) x
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hc : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by norm_num [Fintype.card_perm]
  simpa only [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, Nat.cast_ofNat] using hs

theorem simpleWalkKernel_cube_dominates {d : ℕ} (hd : 3 ≤ d) (x : LatticeSite d) :
    ((6 / (d : ℝ) ^ 3) • embeddedThreeCoordinateKernel hd).coeff x ≤
      (simpleWalkKernel (by omega : 0 < d) ^ 3).coeff x := by
  have h := mul_le_mul_of_nonneg_left (sum_axis_triples_ge hd x)
    (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ)) 3)
  rw [simpleWalkKernel, smul_pow, Fintype.sum_pow]
  change (6 / (d : ℝ) ^ 3) * (embeddedThreeCoordinateKernel hd).coeff x ≤
    (1 / (d : ℝ)) ^ 3 * (∑ w : Fin 3 → Fin d, ∏ j : Fin 3, axisKernel (w j)).coeff x
  calc
    _ = (1 / (d : ℝ)) ^ 3 * (6 * (embeddedThreeCoordinateKernel hd).coeff x) := by ring
    _ ≤ _ := h

theorem threeStepSuccessProbability_bounds {d : ℕ} (hd : 3 ≤ d) :
    0 < 6 / (d : ℝ) ^ 3 ∧ 6 / (d : ℝ) ^ 3 < 1 := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hcube : (27 : ℝ) ≤ (d : ℝ) ^ 3 := by
    calc
      _ = (3 : ℝ) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hdR 3
  constructor
  · positivity
  · apply (div_lt_one (pow_pos hd0 3)).mpr
    linarith

end
end LeanPractice.PathOverlap.Internal
