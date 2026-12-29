module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.FiniteEnvironmentTiltDensity
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction
import LeanPractice.PathOverlap.Internal.LowTemperature.FiniteProductTiltBasic
import Mathlib.Tactic

/-! Pointwise path densities on literal physical time-site sets.
The set is always written locally as the image of times1 through N. Distinct
physical times remain distinct even when the walk revisits a spatial site.
Only the approved density, normalized partition, and literal finite walk are
used; there is no random-law, prefix, box, or size-biased-measure input.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

private theorem physical_path_time_site_injective {d N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) : Function.Injective
      (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)) := by
  intro k l h
  apply Subtype.ext
  exact congrArg (fun q : ℕ+ × LatticeSite d => q.1.val) h

theorem card_physical_path_sites {d N : ℕ} (hd : 0 < d) (s : WalkSteps d N) :
    let B : Finset (ℕ+ × LatticeSite d) := Finset.univ.image
      (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))
    B.card = N := by
  let j : ↥(Finset.Icc (1 : ℕ) N) → ℕ+ × LatticeSite d := fun k =>
    ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
      walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)
  change (Finset.univ.image j).card = N
  have hj : Function.Injective j := physical_path_time_site_injective hd s
  rw [Finset.card_image_of_injective _ hj]
  simp only [Finset.card_univ, Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel]

theorem finiteEnvironmentTiltDensity_path_eq_scaled_weight {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (ξ : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) :
    let B : Finset (ℕ+ × LatticeSite d) := Finset.univ.image
      (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))
    finiteEnvironmentTiltDensity ν (β : ℝ) hExp B ξ =
      Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * polymerPathWeight hd β ξ s := by
  let j : ↥(Finset.Icc (1 : ℕ) N) → ℕ+ × LatticeSite d := fun k =>
    ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
      walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)
  change finiteEnvironmentTiltDensity ν (β : ℝ) hExp (Finset.univ.image j) ξ = _
  have hj : Function.Injective j := physical_path_time_site_injective hd s
  have hcard : (Finset.univ.image j).card = N := card_physical_path_sites hd s
  rw [finiteEnvironmentTiltDensity_eq_exp_sum, Finset.sum_image hj.injOn, hcard]
  change Real.exp ((β : ℝ) * (∑ k : ↥(Finset.Icc (1 : ℕ) N),
    ξ ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
      walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)) -
        (N : ℝ) * cgf id ν (β : ℝ)) =
    Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
      Real.exp ((β : ℝ) * ∑ k : ↥(Finset.Icc (1 : ℕ) N),
        ξ ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))
  rw [← Real.exp_add]
  congr 1
  ring

theorem normalizedPartitionFunction_eq_average_path_density {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (ξ : ℕ+ × LatticeSite d → ℝ) :
    let B : WalkSteps d N → Finset (ℕ+ × LatticeSite d) := fun s => Finset.univ.image
      (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))
    normalizedPartitionFunction hd ν β hExp ξ N =
      (∑ s : WalkSteps d N, finiteEnvironmentTiltDensity ν (β : ℝ) hExp (B s) ξ) /
        (2 * (d : ℝ)) ^ N := by
  change Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
    ((∑ s : WalkSteps d N, polymerPathWeight hd β ξ s) / (2 * (d : ℝ)) ^ N) = _
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  exact (finiteEnvironmentTiltDensity_path_eq_scaled_weight hd ν β hExp ξ s).symm

end
end LeanPractice.PathOverlap.Internal.LowTemperature
