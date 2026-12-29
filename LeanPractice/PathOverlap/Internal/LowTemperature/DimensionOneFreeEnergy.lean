module

public import LeanPractice.PathOverlap.Internal.LowTemperature.DimensionOneChangeMeasure
public import LeanPractice.PathOverlap.Internal.LowTemperature.FiniteProductTiltCost
public import LeanPractice.PathOverlap.Internal.LowTemperature.TiltedBoxPartitionBound
public import LeanPractice.PathOverlap.Internal.LowTemperature.FiniteBoxScales
public import Drafts.PathOverlap.Frozen.FiniteBlockFreeEnergyCriterion
import LeanPractice.PathOverlap.Internal.IidFreeEnergy
import LeanPractice.PathOverlap.Internal.FinitePartitionMaxima
import Mathlib.Tactic

/-! Negative normalized free energy at small positive inverse temperatures in dimension one.

The disorder law determines the upper bound on the inverse temperature.
Once the inverse temperature is fixed, the box scale may depend on it.
The proof controls exponential moments, the cost of changing the measure
and the tilted partition function.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem normalized_free_energy_neg_for_small_temperature_dimension_one
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν) = 0)
    (hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : AdmissibleTemperature ν, β.val ≤ β₀ →
      normalizedFreeEnergy Nat.zero_lt_one ν hmean hsecond hexp β < 0 := by
  obtain ⟨rχ, hrχ, hχ⟩ := exists_near_zero_negative_shift_bound ν hmean hsecond hexp
  obtain ⟨rD, hrD, hD⟩ := exists_small_negative_tilt_cost_bound.{0, 0}
    ν hmean hsecond hexp
  have hexpLaw := hexp
  obtain ⟨a, ha, haexp⟩ := hexpLaw
  refine ⟨min (rχ / 2) (a / 2),
    lt_min (div_pos hrχ (by norm_num)) (div_pos ha (by norm_num)), ?_⟩
  intro β hβsmall
  let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  let r : ℝ := min rD (min (rχ / 2) (a / 2))
  have hr : 0 < r := lt_min hrD
    (lt_min (div_pos hrχ (by norm_num)) (div_pos ha (by norm_num)))
  obtain ⟨k, hkδ, hscale⟩ := exists_finite_box_scale β.val β.property.1 r hr
  let δ : ℝ := 1 / (2 * (k : ℝ) ^ 7)
  let N : ℕ+ := ⟨(k : ℕ) ^ 8, pow_pos k.property _⟩
  let M : ℕ := (k : ℕ) ^ 6
  let A : Finset (ℕ+ × LatticeSite 1) := Finset.univ.image
    (fun q : ↥(Finset.Icc (1 : ℕ) (N : ℕ)) × ↥(Finset.Icc (-(M : ℤ)) (M : ℤ)) =>
      ((⟨q.1.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Finset.mem_Icc.mp q.1.property).1⟩ : ℕ+), fun _ : Fin 1 => q.2.val))
  have hδ0 : 0 ≤ δ := by positivity
  have hδD : δ ≤ rD := hkδ.le.trans (min_le_left _ _)
  have hδχhalf : δ ≤ rχ / 2 :=
    hkδ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδahalf : δ ≤ a / 2 :=
    hkδ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hβχhalf : β.val ≤ rχ / 2 := hβsmall.trans (min_le_left _ _)
  have hβahalf : β.val ≤ a / 2 := hβsmall.trans (min_le_right _ _)
  have hβχ : (b : ℝ) < rχ := by
    change β.val < rχ
    linarith only [hβχhalf, hrχ]
  have hδχ : δ < rχ := by linarith only [hδχhalf, hrχ]
  have hδabs : |δ| ≤ a := by
    rw [abs_of_nonneg hδ0]
    linarith only [hδahalf, ha]
  have hβabs : |(b : ℝ)| ≤ a := by
    rw [abs_of_nonneg b.coe_nonneg]
    change β.val ≤ a
    linarith only [hβahalf, ha]
  have hshiftabs : |(b : ℝ) - δ| ≤ a := by
    rw [abs_le]
    change -a ≤ β.val - δ ∧ β.val - δ ≤ a
    constructor
    · linarith only [β.property.1, hδahalf, ha]
    · linarith only [hβahalf, hδ0, ha]
  have hneg : Integrable (fun x : ℝ => Real.exp (-δ * x)) ν :=
    integrable_exp_mul_of_integrable_exp_abs ν haexp
      (by simpa only [abs_neg] using hδabs)
  have hpos : Integrable (fun x : ℝ => Real.exp (δ * x)) ν :=
    integrable_exp_mul_of_integrable_exp_abs ν haexp hδabs
  have hopp : Integrable (fun x : ℝ => Real.exp (- -δ * x)) ν := by
    simpa only [neg_neg] using hpos
  have hβexp : Integrable (fun x : ℝ => Real.exp ((b : ℝ) * x)) ν :=
    integrable_exp_mul_of_integrable_exp_abs ν haexp hβabs
  have hshift : Integrable (fun x : ℝ => Real.exp (((b : ℝ) - δ) * x)) ν :=
    integrable_exp_mul_of_integrable_exp_abs ν haexp hshiftabs
  have hshiftbound := hχ (b : ℝ) δ b.coe_nonneg hβχ hδ0 hδχ
  let Q : Measure ((ℕ+ × LatticeSite 1) → ℝ) :=
    Measure.infinitePi (fun _ : ℕ+ × LatticeSite 1 => ν)
  let ω : (ℕ+ × LatticeSite 1) → ((ℕ+ × LatticeSite 1) → ℝ) → ℝ :=
    fun j z => z j
  have hi : iIndepFun ω Q := canonical_disorder_iIndepFun 1 ν
  have hLaw : ∀ j, IdentDistrib (ω j) id Q ν := canonical_disorder_identDistrib 1 ν
  let X : ((ℕ+ × LatticeSite 1) → ℝ) → ℝ := fun z =>
    normalizedPartitionFunction Nat.zero_lt_one ν b hβexp (fun j => ω j z) N
  let g : ((ℕ+ × LatticeSite 1) → ℝ) → ℝ := fun z =>
    finiteEnvironmentTiltDensity ν (-δ) hneg A (fun j => ω j z)
  have hinv : Integrable (fun z => (g z)⁻¹) Q :=
    integrable_inv_finiteEnvironmentTiltDensity ν (-δ) hneg hopp Q ω hi hLaw A
  obtain ⟨hnegCost, hcostAt⟩ := hD δ hδ0 hδD
  have hcostSqrt : Real.sqrt (∫ z, (g z)⁻¹ ∂Q) ≤
      Real.exp ((A.card : ℝ) * δ ^ 2) := (hcostAt Q ω hi hLaw A).2.2
  have hcardCost : (A.card : ℝ) * δ ^ 2 ≤ 3 / 4 :=
    one_dimensional_box_card_mul_scale_sq_le k
  have hcost : Real.sqrt (∫ z, (g z)⁻¹ ∂Q) ≤ Real.exp (3 / 4 : ℝ) :=
    hcostSqrt.trans (Real.exp_le_exp.mpr hcardCost)
  have htilt := one_dimensional_box_tilt_integer_scale
    ν b hβexp Q ω hi hLaw k hneg hshift hshiftbound
  have hprod : Integrable (fun z => g z * X z) Q := htilt.1
  have hweighted : (∫ z, g z * X z ∂Q) ≤
      Real.exp (-(b : ℝ) * (k : ℝ) / 4) +
        2 * (k : ℝ) ^ 8 * Real.exp (-(k : ℝ) ^ 4 / 2) := htilt.2
  have hsqrt := integrable_sqrt_and_integral_sqrt_le_change_of_measure Q X g
    (Filter.Eventually.of_forall fun z =>
      (LeanPractice.PathOverlap.Internal.normalizedPartitionFunction_pos
        Nat.zero_lt_one ν b hβexp (fun j => ω j z) N).le)
    (Filter.Eventually.of_forall fun z => finiteEnvironmentTiltDensity_pos ν (-δ) hneg A _)
    hinv hprod
  have hmoment : (∫ z, Real.sqrt (X z) ∂Q) ≤
      Real.exp (3 / 4 : ℝ) *
        Real.sqrt (Real.exp (-(b : ℝ) * (k : ℝ) / 4) +
          2 * (k : ℝ) ^ 8 * Real.exp (-(k : ℝ) ^ 4 / 2)) := by
    apply hsqrt.2.trans
    exact mul_le_mul hcost (Real.sqrt_le_sqrt hweighted)
      (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hsmall : (∫ z, Real.sqrt (X z) ∂Q) ≤
      1 / (Real.sqrt 2 * (2 * (k : ℝ) ^ 8 + 1)) := hmoment.trans hscale
  have hN : (N : ℝ) = (k : ℝ) ^ 8 := by
    change (((k : ℕ) ^ 8 : ℕ) : ℝ) = _
    exact Nat.cast_pow _ _
  have hcriterion : (∫ z, Real.sqrt (X z) ∂Q) ≤
      1 / (Real.sqrt 2 * (2 * (N : ℝ) + 1) ^ 1) := by
    simpa only [hN, pow_one] using hsmall
  have hF := LeanPractice.PathOverlap.normalized_free_energy_le_of_small_sqrt_moment
    ν hmean hsecond hexp 1 Nat.zero_lt_one β ((ℕ+ × LatticeSite 1) → ℝ)
      Q ω hi hLaw N hcriterion
  exact hF.trans_lt (div_neg_of_neg_of_pos
    (neg_neg_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    (Nat.cast_pos.mpr N.property))

end
end LeanPractice.PathOverlap.Internal.LowTemperature
