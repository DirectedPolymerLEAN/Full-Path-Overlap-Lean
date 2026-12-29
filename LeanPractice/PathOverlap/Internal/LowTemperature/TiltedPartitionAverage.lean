module

public import LeanPractice.PathOverlap.Internal.LowTemperature.FiniteProductTiltMixed
public import LeanPractice.PathOverlap.Internal.LowTemperature.PathDensityIdentity
import Mathlib.Tactic

/-! Finite-sum integration of the approved environment density against W_N.

The path sites are the literal image of physical times one through N, exactly
as in PathDensityIdentity. The mixed-density input supplies each product's
integrability and expectation at the genuine three selected moments. No
additional tilted law, event, walk carrier or density is introduced.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal
universe u
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

private theorem density_mul_partition_eq_average_products {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hβ : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (t : ℝ) (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (A : Finset (ℕ+ × LatticeSite d)) (ξ : ℕ+ × LatticeSite d → ℝ) :
    let B : WalkSteps d N → Finset (ℕ+ × LatticeSite d) := fun s => Finset.univ.image
      (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))
    finiteEnvironmentTiltDensity ν t ht A ξ * normalizedPartitionFunction hd ν β hβ ξ N =
      (∑ s : WalkSteps d N, finiteEnvironmentTiltDensity ν t ht A ξ *
        finiteEnvironmentTiltDensity ν (β : ℝ) hβ (B s) ξ) / (2 * (d : ℝ)) ^ N := by
  rw [normalizedPartitionFunction_eq_average_path_density hd ν β hβ ξ,
    ← mul_div_assoc, Finset.mul_sum]

theorem integrable_finiteEnvironmentTiltDensity_mul_normalizedPartitionFunction
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (hβ : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (t : ℝ) (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (htβ : Integrable (fun x : ℝ => Real.exp ((t + (β : ℝ)) * x)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (A : Finset (ℕ+ × LatticeSite d)) (N : ℕ) :
    Integrable (fun z => finiteEnvironmentTiltDensity ν t ht A (fun j => ω j z) *
      normalizedPartitionFunction hd ν β hβ (fun j => ω j z) N) P := by
  let B : WalkSteps d N → Finset (ℕ+ × LatticeSite d) := fun s => Finset.univ.image
    (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
      ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
        walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))
  have hEach (s : WalkSteps d N) :
      Integrable (fun z => finiteEnvironmentTiltDensity ν t ht A (fun j => ω j z) *
        finiteEnvironmentTiltDensity ν (β : ℝ) hβ (B s) (fun j => ω j z)) P :=
    integrable_finiteEnvironmentTiltDensity_mul ν t (β : ℝ) ht hβ htβ P ω hi hLaw A (B s)
  have hsum : Integrable (fun z => ∑ s : WalkSteps d N,
      finiteEnvironmentTiltDensity ν t ht A (fun j => ω j z) *
        finiteEnvironmentTiltDensity ν (β : ℝ) hβ (B s) (fun j => ω j z)) P :=
    integrable_finsetSum _ (fun s _ => hEach s)
  apply (hsum.div_const ((2 * (d : ℝ)) ^ N)).congr
  exact Filter.Eventually.of_forall (fun z =>
    (density_mul_partition_eq_average_products hd ν β hβ t ht A (fun j => ω j z)).symm)

theorem integral_finiteEnvironmentTiltDensity_mul_normalizedPartitionFunction
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (hβ : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (t : ℝ) (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (htβ : Integrable (fun x : ℝ => Real.exp ((t + (β : ℝ)) * x)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (A : Finset (ℕ+ × LatticeSite d)) (N : ℕ) :
    let B : WalkSteps d N → Finset (ℕ+ × LatticeSite d) := fun s => Finset.univ.image
      (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))
    (∫ z, finiteEnvironmentTiltDensity ν t ht A (fun j => ω j z) *
      normalizedPartitionFunction hd ν β hβ (fun j => ω j z) N ∂P) =
      (∑ s : WalkSteps d N, Real.exp (((A ∩ B s).card : ℝ) *
        (cgf id ν (t + (β : ℝ)) - cgf id ν t - cgf id ν (β : ℝ)))) /
        (2 * (d : ℝ)) ^ N := by
  let B : WalkSteps d N → Finset (ℕ+ × LatticeSite d) := fun s => Finset.univ.image
    (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
      ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
        walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))
  have hEach (s : WalkSteps d N) :
      Integrable (fun z => finiteEnvironmentTiltDensity ν t ht A (fun j => ω j z) *
        finiteEnvironmentTiltDensity ν (β : ℝ) hβ (B s) (fun j => ω j z)) P :=
    integrable_finiteEnvironmentTiltDensity_mul ν t (β : ℝ) ht hβ htβ P ω hi hLaw A (B s)
  calc
    _ = ∫ z, (∑ s : WalkSteps d N,
        finiteEnvironmentTiltDensity ν t ht A (fun j => ω j z) *
          finiteEnvironmentTiltDensity ν (β : ℝ) hβ (B s) (fun j => ω j z)) /
        (2 * (d : ℝ)) ^ N ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall (fun z =>
        density_mul_partition_eq_average_products hd ν β hβ t ht A (fun j => ω j z)))
    _ = (∑ s : WalkSteps d N, ∫ z,
        finiteEnvironmentTiltDensity ν t ht A (fun j => ω j z) *
          finiteEnvironmentTiltDensity ν (β : ℝ) hβ (B s) (fun j => ω j z) ∂P) /
        (2 * (d : ℝ)) ^ N := by
      rw [integral_div, integral_finsetSum _ (fun s _ => hEach s)]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      exact integral_finiteEnvironmentTiltDensity_mul ν t (β : ℝ) ht hβ htβ
        P ω hi hLaw A (B s)

end
end LeanPractice.PathOverlap.Internal.LowTemperature
