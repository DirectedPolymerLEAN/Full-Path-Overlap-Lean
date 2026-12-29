module

public import LeanPractice.PathOverlap.Internal.PolymerErrorMomentBound
public import LeanPractice.PathOverlap.Internal.PhaseAbsorption
public import LeanPractice.PathOverlap.Internal.PolymerRevealDavis
import Mathlib.Tactic

/-! The strict-phase expected comparison, retaining the original disorder weights. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LeanPractice.PathOverlap.Internal
public section
universe u
section FixedParameters
variable {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)

theorem polymerGreenPotential_le_maxima
    (ω : ℕ+ × LatticeSite d → ℝ) (N n₀ : ℕ+) :
    kernelPotential (finiteWalkGreenKernel hd n₀.val) (endpointPartitionKernel hd ν β hExp ω N.val) ≤
      (n₀ : ℝ) * normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N.val *
        polymerRevealMaximum hd ν β hExp ω N.val := by
  have h := finiteWalkGreen_potential_bound hd n₀.val (endpointPartitionKernel hd ν β hExp ω N.val)
    (normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N.val)
    (endpointPartitionKernel_nonneg hd ν β hExp ω N.val)
    (endpointPartitionKernel_le_pointMax hd ν β hExp ω N.val N.val le_rfl)
  rw [kernelMass_endpointPartitionKernel] at h
  have hW := ((normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω N.val).1.1 N.val le_rfl).trans
    (planeMax_le_polymerRevealMaximum hd ν β hExp ω N.val)
  have hm : 0 ≤ (n₀ : ℝ) * normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N.val :=
    mul_nonneg (by exact_mod_cast n₀.pos.le) (normalizedPointToPointPartitionFunctionMax_nonneg hd ν β hExp ω N.val)
  exact h.trans (mul_le_mul_of_nonneg_left hW hm)

theorem sqrt_polymerGreenPotential_le_maxima
    (ω : ℕ+ × LatticeSite d → ℝ) (N n₀ : ℕ+) :
    Real.sqrt (kernelPotential (finiteWalkGreenKernel hd n₀.val) (endpointPartitionKernel hd ν β hExp ω N.val)) ≤
      Real.sqrt (n₀ : ℝ) * Real.sqrt
        (normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N.val * polymerRevealMaximum hd ν β hExp ω N.val) := by
  have h := Real.sqrt_le_sqrt (polymerGreenPotential_le_maxima hd ν β hExp ω N n₀)
  have hn₀ : 0 ≤ (n₀ : ℝ) := by exact_mod_cast n₀.pos.le
  rwa [mul_assoc, Real.sqrt_mul hn₀] at h

theorem integrable_sqrt_maxima_product {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ) :
    Integrable (fun z => Real.sqrt
      (normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N *
        polymerRevealMaximum hd ν β hExp (fun j => ω j z) N)) P := by
  let M := fun z => normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N
  let Z := fun z => polymerRevealMaximum hd ν β hExp (fun j => ω j z) N
  have hM : Integrable M P := integrable_normalizedPointToPointPartitionFunctionMax hd ν β hExp P ω hi hLaw N
  have hZ : Integrable Z P := integrable_polymerRevealMaximum hd ν β hExp P ω hi hLaw N
  have hdom : Integrable (fun z => (1 / 2 : ℝ) * Z z + (1 / 2 : ℝ) * M z) P :=
    (hZ.const_mul _).add (hM.const_mul _)
  apply hdom.mono' (hM.aemeasurable.mul hZ.aemeasurable).sqrt.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hz : 0 ≤ Z z := zero_le_one.trans (one_le_polymerRevealMaximum hd ν β hExp (fun j => ω j z) N)
    have hm : 0 ≤ M z := normalizedPointToPointPartitionFunctionMax_nonneg hd ν β hExp (fun j => ω j z) N
    simp only [Pi.mul_apply]
    rw [mul_comm (M z) (Z z)]
    have h := sqrt_product_young (Z z) (M z) (1 / 2) hz hm (by norm_num)
    norm_num at h
    exact h

theorem integral_sqrt_maxima_product_young {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ)
    (t : ℝ) (ht : 0 < t) :
    (∫ z, Real.sqrt (normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N *
      polymerRevealMaximum hd ν β hExp (fun j => ω j z) N) ∂P) ≤
        t * (∫ z, polymerRevealMaximum hd ν β hExp (fun j => ω j z) N ∂P) +
          (1 / (4 * t)) * (∫ z, normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N ∂P) := by
  let M := fun z => normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N
  let Z := fun z => polymerRevealMaximum hd ν β hExp (fun j => ω j z) N
  have hM : Integrable M P := integrable_normalizedPointToPointPartitionFunctionMax hd ν β hExp P ω hi hLaw N
  have hZ : Integrable Z P := integrable_polymerRevealMaximum hd ν β hExp P ω hi hLaw N
  have hI := integral_mono (integrable_sqrt_maxima_product hd ν β hExp P ω hi hLaw N)
    ((hZ.const_mul t).add (hM.const_mul (1 / (4 * t)))) (fun z => ?_)
  · have hadd := integral_add (hZ.const_mul t) (hM.const_mul (1 / (4 * t)))
    simp only [Pi.add_apply] at hI hadd
    rw [hadd, integral_const_mul, integral_const_mul] at hI
    exact hI
  · rw [mul_comm (M z) (Z z)]
    exact sqrt_product_young (Z z) (M z) t
      (zero_le_one.trans (one_le_polymerRevealMaximum hd ν β hExp (fun j => ω j z) N))
      (normalizedPointToPointPartitionFunctionMax_nonneg hd ν β hExp (fun j => ω j z) N) ht

theorem sqrt_polymer_variation_error_bound
    (ω : ℕ+ × LatticeSite d → ℝ) (N n₀ : ℕ+) (K H : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hv : 0 < ∫ y, truncatedSquare (fun t => normalizedDisorderWeight ν β hExp t - 1) K y ∂ν)
    (hc : 0 ≤ finiteCollisionGreen hd n₀ - ε - (1 + ε) /
      (∫ y, truncatedSquare (fun t => normalizedDisorderWeight ν β hExp t - 1) K y ∂ν))
    (hTail : 8 * (n₀ : ℝ) * upperTailMean ν (fun y => normalizedDisorderWeight ν β hExp y - 1) H ≤ ε) :
    let v := ∫ y, truncatedSquare (fun t => normalizedDisorderWeight ν β hExp t - 1) K y ∂ν
    let q := (1 + ε) / v
    Real.sqrt (finiteCollisionGreen hd n₀ - ε - q) * Real.sqrt (polymerRevealVariation hd ν β hExp ω N.val) ≤
      Real.sqrt (n₀ : ℝ) * Real.sqrt (normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N.val *
        polymerRevealMaximum hd ν β hExp ω N.val) +
      max 1 (Real.sqrt q) * (Real.sqrt |polymerLinearError hd ν β hExp ω N n₀ H| +
        Real.sqrt |polymerSquareError hd ν β hExp ω N K|) := by
  intro v q
  let A := polymerAccumulatedAverageEnergy hd ν β hExp ω N
  let V := polymerRevealVariation hd ν β hExp ω N.val
  let B := kernelPotential (finiteWalkGreenKernel hd n₀.val) (endpointPartitionKernel hd ν β hExp ω N.val)
  let B₀ := kernelPotential (finiteWalkGreenKernel hd n₀.val) (endpointPartitionKernel hd ν β hExp ω 0)
  let L := polymerLinearError hd ν β hExp ω N n₀ H
  let U := polymerSquareError hd ν β hExp ω N K
  have hq : 0 ≤ q := div_nonneg (by linarith only [hε]) hv.le
  have hB : 0 ≤ B := finiteWalkGreen_potential_nonneg hd n₀.val _
  have hB₀ : 0 ≤ B₀ := finiteWalkGreen_potential_nonneg hd n₀.val _
  have htrunc := polymer_truncated_square hd ν β hExp ω N K
  have hdrift := polymer_green_drift hd ν β hExp ω N n₀ H ε hTail
  have hvar := realized_variation_bound (finiteCollisionGreen hd n₀) ε v B B₀ A V L U hε hv hB₀ htrunc hdrift
  have hroot := sqrt_realized_variation_bound (finiteCollisionGreen hd n₀ - ε - q) V B q L U hc hB hq hvar
  have hpotential := sqrt_polymerGreenPotential_le_maxima hd ν β hExp ω N n₀
  have hL := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (Real.sqrt q)) (Real.sqrt_nonneg |L|)
  have hU := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (Real.sqrt q)) (Real.sqrt_nonneg |U|)
  change _ ≤ _ + max 1 (Real.sqrt q) * (Real.sqrt |L| + Real.sqrt |U|)
  nlinarith only [hroot, hpotential, hL, hU]

end FixedParameters

end
end LeanPractice.PathOverlap.Internal
