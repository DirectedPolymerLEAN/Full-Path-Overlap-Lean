module

public import LeanPractice.PathOverlap.Internal.GlobalPolymerErrors
import LeanPractice.PathOverlap.Internal.SquareRootYoung
import Mathlib.Tactic

/-! Fixed-horizon square-root finiteness uses only first moments of the point maximum. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
namespace LeanPractice.PathOverlap.Internal
public section
variable {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)

theorem sqrt_polymerAccumulatedAverageEnergy_le
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) :
    Real.sqrt (polymerAccumulatedAverageEnergy hd ν β hExp ω N) ≤
      Real.sqrt (N.val * (latticeBox d (N.val + 1)).card : ℕ) *
        normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N.val := by
  have h := Real.sqrt_le_sqrt (polymerAccumulatedAverageEnergy_le_pointMax hd ν β hExp ω N)
  rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs,
    abs_of_nonneg (normalizedPointToPointPartitionFunctionMax_nonneg hd ν β hExp ω N.val)] at h

theorem measurable_polymerAccumulatedAverageEnergy {Ω : Type*} [MeasurableSpace Ω]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j)) (N : ℕ+) :
    Measurable (fun z => polymerAccumulatedAverageEnergy hd ν β hExp (fun j => ω j z) N) := by
  let s := latticeBox d (N.val + 1)
  let hs := latticeBox_nonempty d (N.val + 1)
  have heq : (fun z => polymerAccumulatedAverageEnergy hd ν β hExp (fun j => ω j z) N) =
      fun z => ∑ r ∈ Finset.range (N.val * s.card), polymerSquareErrorCoefficient hd ν β hExp ω s hs r z := by
    funext z
    exact (sum_polymerSquareErrorCoefficient hd ν β hExp ω N z).symm
  rw [heq]
  apply Finset.measurable_sum
  intro r hr
  exact ((stronglyMeasurable_polymerSquareErrorCoefficient hd ν β hExp ω hMeas s hs N.val r
    (Finset.mem_range.mp hr)).mono ((revealFiltration ω hMeas s hs N.val).le r)).measurable

theorem integrable_sqrt_polymerAccumulatedAverageEnergy_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j))
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ+) :
    Integrable (fun z => Real.sqrt (polymerAccumulatedAverageEnergy hd ν β hExp (fun j => ω j z) N)) P := by
  have hM := (integrable_normalizedPointToPointPartitionFunctionMax hd ν β hExp P ω hi hLaw N.val).const_mul
    (Real.sqrt (N.val * (latticeBox d (N.val + 1)).card : ℕ))
  apply hM.mono'
    (measurable_polymerAccumulatedAverageEnergy hd ν β hExp ω hMeas N).sqrt.stronglyMeasurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_polymerAccumulatedAverageEnergy_le hd ν β hExp (fun j => ω j z) N

theorem integrable_sqrt_polymerAccumulatedAverageEnergy {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ+) :
    Integrable (fun z => Real.sqrt (polymerAccumulatedAverageEnergy hd ν β hExp (fun j => ω j z) N)) P := by
  obtain ⟨X, hm, hXi, hXL, he⟩ := exists_measurable_iid_versions P ν ω hi hLaw
  apply (integrable_sqrt_polymerAccumulatedAverageEnergy_measurable hd ν β hExp P X hm hXi hXL N).congr
  exact he.mono fun z hz => congrArg (fun η => Real.sqrt (polymerAccumulatedAverageEnergy hd ν β hExp η N)) hz.symm

theorem integrable_fourth_root_of_variance_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B M A : Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hBm : Measurable B) (hM : Integrable M P) (hA : Integrable (fun z => Real.sqrt (A z)) P)
    (hM0 : ∀ z, 0 ≤ M z) (hB : ∀ z, B z ≤ C * M z ^ 2 * A z) :
    Integrable (fun z => Real.sqrt (Real.sqrt (B z))) P := by
  have hdom : Integrable (fun z => Real.sqrt (A z) + (9 * Real.sqrt C / 4) * M z) P :=
    hA.add (hM.const_mul _)
  apply hdom.mono' hBm.sqrt.sqrt.stronglyMeasurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h := sqrt_sqrt_le_young (B z) C (M z) (A z) 1 hC (hM0 z) zero_lt_one (hB z)
    norm_num only [one_mul, mul_one] at h
    have h0 := Real.sqrt_nonneg (Real.sqrt (B z))
    linarith only [h, h0]


theorem measurable_finiteNoiseSum_revealNoise {G Ω : Type*} [DecidableEq G] [mΩ : MeasurableSpace Ω]
    (ω : (ℕ+ × G) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j))
    (s : Finset G) (hs : s.Nonempty) (N : ℕ) (φ : ℝ → ℝ) (hmφ : Measurable φ)
    (c : ℕ → Ω → ℝ)
    (hc : ∀ r < N * s.card, StronglyMeasurable[revealFiltration ω hMeas s hs N r] (c r)) :
    Measurable (finiteNoiseSum c (revealNoise ω s hs φ) (N * s.card)) := by
  have h := stronglyMeasurable_finiteNoiseSum (revealFiltration ω hMeas s hs N) c
    (revealNoise ω s hs φ) (N * s.card) hc
    (fun r hr => stronglyMeasurable_revealNoise_next ω hMeas s hs N r hr φ hmφ)
  exact (h.mono ((revealFiltration ω hMeas s hs N).le _)).measurable

theorem measurable_polymerLinearError {Ω : Type*} [MeasurableSpace Ω]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j))
    (N n₀ : ℕ+) (H : ℕ) :
    Measurable (fun z => polymerLinearError hd ν β hExp (fun j => ω j z) N n₀ H) := by
  let s := latticeBox d (N.val + 1)
  let hs := latticeBox_nonempty d (N.val + 1)
  let φ := centeredUpperTruncation ν (fun y => normalizedDisorderWeight ν β hExp y - 1) H
  have hmφ : Measurable φ := measurable_centeredUpperTruncation ν (measurable_normalizedWeightDefect ν β hExp) H
  have h := measurable_finiteNoiseSum_revealNoise ω hMeas s hs N.val φ hmφ
    (polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀)
    (fun r hr => stronglyMeasurable_polymerLinearErrorCoefficient hd ν β hExp ω hMeas s hs n₀ N.val r hr)
  have heq : finiteNoiseSum (polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀)
      (revealNoise ω s hs φ) (N.val * s.card) =
      fun z => polymerLinearError hd ν β hExp (fun j => ω j z) N n₀ H := by
    funext z
    exact finiteNoiseSum_polymerLinearError hd ν β hExp ω N n₀ H z
  rwa [heq] at h

theorem measurable_polymerSquareError {Ω : Type*} [MeasurableSpace Ω]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j))
    (N : ℕ+) (K : ℕ) :
    Measurable (fun z => polymerSquareError hd ν β hExp (fun j => ω j z) N K) := by
  let s := latticeBox d (N.val + 1)
  let hs := latticeBox_nonempty d (N.val + 1)
  let ξ := fun y => normalizedDisorderWeight ν β hExp y - 1
  let φ := fun y => truncatedSquare ξ K y - ∫ t, truncatedSquare ξ K t ∂ν
  have hmφ : Measurable φ := (measurable_truncatedSquare (measurable_normalizedWeightDefect ν β hExp) K).sub_const _
  have h := measurable_finiteNoiseSum_revealNoise ω hMeas s hs N.val φ hmφ
    (polymerSquareErrorCoefficient hd ν β hExp ω s hs)
    (fun r hr => stronglyMeasurable_polymerSquareErrorCoefficient hd ν β hExp ω hMeas s hs N.val r hr)
  have heq : finiteNoiseSum (polymerSquareErrorCoefficient hd ν β hExp ω s hs)
      (revealNoise ω s hs φ) (N.val * s.card) =
      fun z => polymerSquareError hd ν β hExp (fun j => ω j z) N K := by
    funext z
    exact finiteNoiseSum_polymerSquareError hd ν β hExp ω N K z
  rwa [heq] at h

theorem measurable_polymerErrorVariances {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j))
    (N n₀ : ℕ+) (vζ vψ : ℝ≥0) :
    let s := latticeBox d (N.val + 1)
    let hs := latticeBox_nonempty d (N.val + 1)
    Measurable (finiteNoiseVariance vζ (polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀) (N.val * s.card)) ∧
      Measurable (finiteNoiseVariance vψ (polymerSquareErrorCoefficient hd ν β hExp ω s hs) (N.val * s.card)) := by
  intro s hs
  constructor
  · apply (stronglyMeasurable_finiteNoiseVariance mΩ vζ _ _ ?_).measurable
    intro r hr
    exact (stronglyMeasurable_polymerLinearErrorCoefficient hd ν β hExp ω hMeas s hs n₀ N.val r hr).mono
      ((revealFiltration ω hMeas s hs N.val).le r)
  · apply (stronglyMeasurable_finiteNoiseVariance mΩ vψ _ _ ?_).measurable
    intro r hr
    exact (stronglyMeasurable_polymerSquareErrorCoefficient hd ν β hExp ω hMeas s hs N.val r hr).mono
      ((revealFiltration ω hMeas s hs N.val).le r)


theorem integrable_sqrt_abs_of_lintegral_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f g : Ω → ℝ) (c : ℝ≥0)
    (hf : AEMeasurable f P) (hg : Integrable g P) (hg0 : 0 ≤ᵐ[P] g)
    (hbound : (∫⁻ z, ENNReal.ofReal (Real.sqrt |f z|) ∂P) ≤
      (c : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (g z) ∂P) :
    Integrable (fun z => Real.sqrt |f z|) P ∧
      (∫ z, Real.sqrt |f z| ∂P) ≤ (c : ℝ) * ∫ z, g z ∂P := by
  have hm : AEMeasurable (fun z => Real.sqrt |f z|) P :=
    (continuous_abs.measurable.comp_aemeasurable hf).sqrt
  have hnn : 0 ≤ᵐ[P] fun z => Real.sqrt |f z| := Filter.Eventually.of_forall fun z => Real.sqrt_nonneg _
  have hi : Integrable (fun z => Real.sqrt |f z|) P := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]
    exact hbound.trans_lt (ENNReal.mul_lt_top (by finiteness) hg.lintegral_lt_top)
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,
    ← ofReal_integral_eq_lintegral_ofReal hg hg0] at hbound
  have h := ENNReal.toReal_mono (by finiteness) hbound
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.toReal_ofReal (integral_nonneg_of_ae hg0)] using h


theorem integral_fourth_root_le_young {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B M A : Ω → ℝ) (C t : ℝ) (hC : 0 ≤ C) (ht : 0 < t)
    (hiB : Integrable (fun z => Real.sqrt (Real.sqrt (B z))) P)
    (hiM : Integrable M P) (hiA : Integrable (fun z => Real.sqrt (A z)) P)
    (hM0 : ∀ z, 0 ≤ M z) (hB : ∀ z, B z ≤ C * M z ^ 2 * A z) :
    3 * (∫ z, Real.sqrt (Real.sqrt (B z)) ∂P) ≤
      t * (∫ z, Real.sqrt (A z) ∂P) + (9 * Real.sqrt C / (4 * t)) * (∫ z, M z ∂P) := by
  have h := integral_mono (hiB.const_mul 3)
    ((hiA.const_mul t).add (hiM.const_mul (9 * Real.sqrt C / (4 * t))))
    (fun z => sqrt_sqrt_le_young (B z) C (M z) (A z) t hC (hM0 z) ht (hB z))
  have hadd := integral_add (hiA.const_mul t) (hiM.const_mul (9 * Real.sqrt C / (4 * t)))
  simp only [Pi.add_apply] at h hadd
  rw [hadd, integral_const_mul, integral_const_mul, integral_const_mul] at h
  exact h

end
end LeanPractice.PathOverlap.Internal
