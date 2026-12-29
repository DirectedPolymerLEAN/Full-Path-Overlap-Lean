module

public import LeanPractice.PathOverlap.Internal.PolymerErrorIntegrability
import Mathlib.Tactic

/-! Finite first moments of the two source square-root errors. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
namespace LeanPractice.PathOverlap.Internal
public section
universe u
variable {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)

theorem polymer_error_root_bounds_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ j, Measurable (ω j)) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N n₀ : ℕ+) (K H : ℕ) :
    let ξ := fun y => normalizedDisorderWeight ν β hExp y - 1
    let ζ := centeredUpperTruncation ν ξ H
    let ψ := fun y => truncatedSquare ξ K y - ∫ t, truncatedSquare ξ K t ∂ν
    let vζ : ℝ≥0 := ⟨∫ y, ζ y ^ 2 ∂ν, integral_nonneg (fun y => sq_nonneg (ζ y))⟩
    let vψ : ℝ≥0 := ⟨∫ y, ψ y ^ 2 ∂ν, integral_nonneg (fun y => sq_nonneg (ψ y))⟩
    let s := latticeBox d (N.val + 1)
    let hs := latticeBox_nonempty d (N.val + 1)
    let BL := finiteNoiseVariance vζ (polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀) (N.val * s.card)
    let BU := finiteNoiseVariance vψ (polymerSquareErrorCoefficient hd ν β hExp ω s hs) (N.val * s.card)
    Integrable (fun z => Real.sqrt |polymerLinearError hd ν β hExp (fun j => ω j z) N n₀ H|) P ∧
      Integrable (fun z => Real.sqrt |polymerSquareError hd ν β hExp (fun j => ω j z) N K|) P ∧
      Integrable (fun z => Real.sqrt (Real.sqrt (BL z))) P ∧
      Integrable (fun z => Real.sqrt (Real.sqrt (BU z))) P ∧
      (∫ z, Real.sqrt |polymerLinearError hd ν β hExp (fun j => ω j z) N n₀ H| ∂P) ≤
        3 * (∫ z, Real.sqrt (Real.sqrt (BL z)) ∂P) ∧
      (∫ z, Real.sqrt |polymerSquareError hd ν β hExp (fun j => ω j z) N K| ∂P) ≤
        3 * (∫ z, Real.sqrt (Real.sqrt (BU z)) ∂P) := by
  intro ξ ζ ψ vζ vψ s hs BL BU
  let A := fun z => polymerAccumulatedAverageEnergy hd ν β hExp (fun j => ω j z) N
  let M := fun z => normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N.val
  let CL : ℝ := 4 * (n₀ : ℝ) ^ 2 * vζ
  let CU : ℝ := vψ
  have hM : Integrable M P := integrable_normalizedPointToPointPartitionFunctionMax hd ν β hExp P ω hi hLaw N.val
  have hA : Integrable (fun z => Real.sqrt (A z)) P :=
    integrable_sqrt_polymerAccumulatedAverageEnergy hd ν β hExp P ω hi hLaw N
  have hM0 (z : Ω) : 0 ≤ M z := normalizedPointToPointPartitionFunctionMax_nonneg hd ν β hExp (fun j => ω j z) N.val
  have hBm := measurable_polymerErrorVariances hd ν β hExp ω hMeas N n₀ vζ vψ
  have hBL : Integrable (fun z => Real.sqrt (Real.sqrt (BL z))) P :=
    integrable_fourth_root_of_variance_bound P BL M A CL (by positivity) hBm.1 hM hA hM0
      (finiteNoiseVariance_polymerLinear_le hd ν β hExp ω N n₀ vζ)
  have hBU : Integrable (fun z => Real.sqrt (Real.sqrt (BU z))) P :=
    integrable_fourth_root_of_variance_bound P BU M A CU vψ.property hBm.2 hM hA hM0
      (finiteNoiseVariance_polymerSquare_le hd ν β hExp ω N vψ)
  have hext := polymer_errors_lintegral_le_variances_of_iid hd ν β hExp P ω hi hLaw N n₀ K H
  have hL := integrable_sqrt_abs_of_lintegral_bound P
    (fun z => polymerLinearError hd ν β hExp (fun j => ω j z) N n₀ H)
    (fun z => Real.sqrt (Real.sqrt (BL z))) 3
    (measurable_polymerLinearError hd ν β hExp ω hMeas N n₀ H).aemeasurable hBL
    (Filter.Eventually.of_forall fun z => Real.sqrt_nonneg _) hext.1
  have hU := integrable_sqrt_abs_of_lintegral_bound P
    (fun z => polymerSquareError hd ν β hExp (fun j => ω j z) N K)
    (fun z => Real.sqrt (Real.sqrt (BU z))) 3
    (measurable_polymerSquareError hd ν β hExp ω hMeas N K).aemeasurable hBU
    (Filter.Eventually.of_forall fun z => Real.sqrt_nonneg _) hext.2
  exact ⟨hL.1, hU.1, hBL, hBU, by simpa using hL.2, by simpa using hU.2⟩


theorem polymer_error_moment_bound_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ j, Measurable (ω j)) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N n₀ : ℕ+) (K H : ℕ) (t : ℝ) (ht : 0 < t) :
    let ξ := fun y => normalizedDisorderWeight ν β hExp y - 1
    let ζ := centeredUpperTruncation ν ξ H
    let ψ := fun y => truncatedSquare ξ K y - ∫ u, truncatedSquare ξ K u ∂ν
    let CL := 4 * (n₀ : ℝ) ^ 2 * (∫ y, ζ y ^ 2 ∂ν)
    let CU := ∫ y, ψ y ^ 2 ∂ν
    Integrable (fun z => Real.sqrt |polymerLinearError hd ν β hExp (fun j => ω j z) N n₀ H|) P ∧
      Integrable (fun z => Real.sqrt |polymerSquareError hd ν β hExp (fun j => ω j z) N K|) P ∧
      (∫ z, Real.sqrt |polymerLinearError hd ν β hExp (fun j => ω j z) N n₀ H| ∂P) +
        (∫ z, Real.sqrt |polymerSquareError hd ν β hExp (fun j => ω j z) N K| ∂P) ≤
          t * (∫ z, Real.sqrt (polymerAccumulatedAverageEnergy hd ν β hExp (fun j => ω j z) N) ∂P) +
            (9 * (Real.sqrt CL + Real.sqrt CU) / (2 * t)) *
              (∫ z, normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N.val ∂P) := by
  intro ξ ζ ψ CL CU
  let vζ : ℝ≥0 := ⟨∫ y, ζ y ^ 2 ∂ν, integral_nonneg (fun y => sq_nonneg (ζ y))⟩
  let vψ : ℝ≥0 := ⟨∫ y, ψ y ^ 2 ∂ν, integral_nonneg (fun y => sq_nonneg (ψ y))⟩
  let s := latticeBox d (N.val + 1)
  let hs := latticeBox_nonempty d (N.val + 1)
  let BL := finiteNoiseVariance vζ (polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀) (N.val * s.card)
  let BU := finiteNoiseVariance vψ (polymerSquareErrorCoefficient hd ν β hExp ω s hs) (N.val * s.card)
  let A := fun z => polymerAccumulatedAverageEnergy hd ν β hExp (fun j => ω j z) N
  let M := fun z => normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N.val
  obtain ⟨hLi, hUi, hBLi, hBUi, hL, hU⟩ :=
    polymer_error_root_bounds_measurable hd ν β hExp P ω hMeas hi hLaw N n₀ K H
  have hM := integrable_normalizedPointToPointPartitionFunctionMax hd ν β hExp P ω hi hLaw N.val
  have hA := integrable_sqrt_polymerAccumulatedAverageEnergy hd ν β hExp P ω hi hLaw N
  have hM0 (z : Ω) : 0 ≤ M z := normalizedPointToPointPartitionFunctionMax_nonneg hd ν β hExp (fun j => ω j z) N.val
  have hCL : 0 ≤ CL := mul_nonneg (by positivity) (integral_nonneg fun y => sq_nonneg (ζ y))
  have hCU : 0 ≤ CU := integral_nonneg fun y => sq_nonneg (ψ y)
  have hYL := integral_fourth_root_le_young P BL M A CL (t / 2) hCL (half_pos ht) hBLi hM hA hM0
    (finiteNoiseVariance_polymerLinear_le hd ν β hExp ω N n₀ vζ)
  have hYU := integral_fourth_root_le_young P BU M A CU (t / 2) hCU (half_pos ht) hBUi hM hA hM0
    (finiteNoiseVariance_polymerSquare_le hd ν β hExp ω N vψ)
  refine ⟨hLi, hUi, ?_⟩
  calc
    _ ≤ ((t / 2) * (∫ z, Real.sqrt (A z) ∂P) + (9 * Real.sqrt CL / (4 * (t / 2))) * (∫ z, M z ∂P)) +
        ((t / 2) * (∫ z, Real.sqrt (A z) ∂P) + (9 * Real.sqrt CU / (4 * (t / 2))) * (∫ z, M z ∂P)) :=
      add_le_add (hL.trans hYL) (hU.trans hYU)
    _ = _ := by ring


theorem exists_polymer_error_moment_bound (n₀ : ℕ+) (K H : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (_hi : iIndepFun ω P)
        (_hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ+) (t : ℝ) (_ht : 0 < t),
        Integrable (fun z => Real.sqrt (polymerAccumulatedAverageEnergy hd ν β hExp (fun j => ω j z) N)) P ∧
        Integrable (fun z => Real.sqrt |polymerLinearError hd ν β hExp (fun j => ω j z) N n₀ H|) P ∧
        Integrable (fun z => Real.sqrt |polymerSquareError hd ν β hExp (fun j => ω j z) N K|) P ∧
        (∫ z, Real.sqrt |polymerLinearError hd ν β hExp (fun j => ω j z) N n₀ H| ∂P) +
          (∫ z, Real.sqrt |polymerSquareError hd ν β hExp (fun j => ω j z) N K| ∂P) ≤
            t * (∫ z, Real.sqrt (polymerAccumulatedAverageEnergy hd ν β hExp (fun j => ω j z) N) ∂P) +
              (κ / t) * (∫ z, normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N.val ∂P) := by
  let ξ := fun y => normalizedDisorderWeight ν β hExp y - 1
  let ζ := centeredUpperTruncation ν ξ H
  let ψ := fun y => truncatedSquare ξ K y - ∫ v, truncatedSquare ξ K v ∂ν
  let CL := 4 * (n₀ : ℝ) ^ 2 * (∫ y, ζ y ^ 2 ∂ν)
  let CU := ∫ y, ψ y ^ 2 ∂ν
  let κ := 9 * (Real.sqrt CL + Real.sqrt CU) / 2 + 1
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  refine ⟨κ, hκ, ?_⟩
  intro Ω _ P _ ω hi hLaw N t ht
  obtain ⟨X, hm, hXi, hXL, he⟩ := exists_measurable_iid_versions P ν ω hi hLaw
  obtain ⟨hLi, hUi, hb⟩ := polymer_error_moment_bound_measurable hd ν β hExp P X hm hXi hXL N n₀ K H t ht
  have heL : (fun z => Real.sqrt |polymerLinearError hd ν β hExp (fun j => X j z) N n₀ H|) =ᵐ[P]
      fun z => Real.sqrt |polymerLinearError hd ν β hExp (fun j => ω j z) N n₀ H| :=
    he.mono fun z hz => congrArg (fun η => Real.sqrt |polymerLinearError hd ν β hExp η N n₀ H|) hz.symm
  have heU : (fun z => Real.sqrt |polymerSquareError hd ν β hExp (fun j => X j z) N K|) =ᵐ[P]
      fun z => Real.sqrt |polymerSquareError hd ν β hExp (fun j => ω j z) N K| :=
    he.mono fun z hz => congrArg (fun η => Real.sqrt |polymerSquareError hd ν β hExp η N K|) hz.symm
  have heA : (fun z => Real.sqrt (polymerAccumulatedAverageEnergy hd ν β hExp (fun j => X j z) N)) =ᵐ[P]
      fun z => Real.sqrt (polymerAccumulatedAverageEnergy hd ν β hExp (fun j => ω j z) N) :=
    he.mono fun z hz => congrArg (fun η => Real.sqrt (polymerAccumulatedAverageEnergy hd ν β hExp η N)) hz.symm
  have heM : (fun z => normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => X j z) N.val) =ᵐ[P]
      fun z => normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N.val :=
    he.mono fun z hz => congrArg (fun η => normalizedPointToPointPartitionFunctionMax hd ν β hExp η N.val) hz.symm
  refine ⟨integrable_sqrt_polymerAccumulatedAverageEnergy hd ν β hExp P ω hi hLaw N,
    hLi.congr heL, hUi.congr heU, ?_⟩
  rw [integral_congr_ae heL, integral_congr_ae heU, integral_congr_ae heA, integral_congr_ae heM] at hb
  have hcoef : 9 * (Real.sqrt CL + Real.sqrt CU) / (2 * t) ≤ κ / t := by
    have heq : 9 * (Real.sqrt CL + Real.sqrt CU) / (2 * t) = (κ - 1) / t := by
      dsimp only [κ]
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right (sub_le_self κ zero_le_one) ht.le
  have hM0 : 0 ≤ ∫ z, normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N.val ∂P :=
    integral_nonneg fun z => normalizedPointToPointPartitionFunctionMax_nonneg hd ν β hExp (fun j => ω j z) N.val
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef hM0))

end
end LeanPractice.PathOverlap.Internal
