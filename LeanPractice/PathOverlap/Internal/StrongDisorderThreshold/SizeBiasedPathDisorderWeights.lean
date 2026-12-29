module

public import LeanPractice.PathOverlap.Frozen.StrongDisorder.SizeBiasedPathDisorderMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import LeanPractice.PathOverlap.Internal.LowTemperature.PathDensityIdentity
import LeanPractice.PathOverlap.Internal.LowTemperature.FiniteProductTiltBasic
import LeanPractice.PathOverlap.Internal.FinitePartition

/-!
# The normalized weights in the joint path/disorder measure

Ordinary implementation support for the finite-horizon size-biased construction
used in the manuscript appendix. The pointwise path-density identity and the
actual iid finite-tilt normalization are reused from the completed paper modules.
Physical time-site indices are distinct even when a path revisits a spatial site.
No additional density or disorder-law definition is introduced here.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem aemeasurable_normalized_path_weight {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ j, AEMeasurable (ω j) P) (s : WalkSteps d N) :
    AEMeasurable (fun z => Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
      polymerPathWeight hd β (fun j => ω j z) s) P := by
  let B : Finset (ℕ+ × LatticeSite d) := Finset.univ.image
    (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
      ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
        walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))
  have h := LowTemperature.aemeasurable_finiteEnvironmentTiltDensity
    ν (β : ℝ) hExp P ω hMeas B
  simpa only [B, LowTemperature.finiteEnvironmentTiltDensity_path_eq_scaled_weight] using h

theorem isProbabilityMeasure_withDensity_normalized_path_weight {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (s : WalkSteps d N) :
    IsProbabilityMeasure (P.withDensity (fun z => ENNReal.ofReal
      (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
        polymerPathWeight hd β (fun j => ω j z) s))) := by
  let B : Finset (ℕ+ × LatticeSite d) := Finset.univ.image
    (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
      ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
        walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))
  have h := LowTemperature.isProbabilityMeasure_withDensity_finiteEnvironmentTiltDensity
    ν (β : ℝ) hExp P ω hIndep hLaw B
  simpa only [B, LowTemperature.finiteEnvironmentTiltDensity_path_eq_scaled_weight] using h

theorem normalizedPartitionFunction_ofReal_eq_average_path_weight {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (ξ : ℕ+ × LatticeSite d → ℝ) :
    ENNReal.ofReal (normalizedPartitionFunction hd ν β hExp ξ N) =
      (ENNReal.ofReal ((2 * (d : ℝ)) ^ N))⁻¹ *
        ∑ s : WalkSteps d N, ENNReal.ofReal
          (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * polymerPathWeight hd β ξ s) := by
  have hdenom : 0 < (2 * (d : ℝ)) ^ N := pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hd)) N
  change ENNReal.ofReal (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
    ((∑ s : WalkSteps d N, polymerPathWeight hd β ξ s) / (2 * (d : ℝ)) ^ N)) = _
  rw [← mul_div_assoc, Finset.mul_sum, ENNReal.ofReal_div_of_pos hdenom,
    ENNReal.ofReal_sum_of_nonneg (fun s _ =>
      mul_nonneg (Real.exp_pos _).le (polymerPathWeight_pos hd β ξ s).le),
    ENNReal.div_eq_inv_mul]

end
end LeanPractice.PathOverlap.Internal
