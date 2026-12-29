module

public import LeanPractice.PathOverlap.Internal.ExpectedMaximaComparison
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory
open scoped NNReal
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem expected_normalized_partition_function_max_le_point_to_point_max : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
  (d : ℕ) (hd : 0 < d) (_hd3 : 3 ≤ d)
  (_hχG : 1 < normalizedDisorderWeightVariance ν β hExp * walkCollisionGreenFunction hd),
  ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P)
      (_hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ+),
      Integrable (fun z => normalizedPartitionFunctionMax hd ν β hExp
        (fun j => ω j z) (N : ℕ)) P ∧
      Integrable (fun z => normalizedPointToPointPartitionFunctionMax hd ν β hExp
        (fun j => ω j z) (N : ℕ)) P ∧
      (∫ z, normalizedPartitionFunctionMax hd ν β hExp
        (fun j => ω j z) (N : ℕ) ∂P) ≤
        C * (∫ z, normalizedPointToPointPartitionFunctionMax hd ν β hExp
          (fun j => ω j z) (N : ℕ) ∂P)
) :=
by
  intro ν _ β hExp d hd _hd3 hχG
  obtain ⟨K, n₀, ε, H, hv, hε, hmargin, _hH, _htail0, htail⟩ :=
    exists_strict_phase_cutoffs ν β hExp hd hχG
  let v := ∫ y, truncatedSquare (fun t => normalizedDisorderWeight ν β hExp t - 1) K y ∂ν
  let q := (1 + ε) / v
  let c := finiteCollisionGreen hd n₀ - ε - q
  have hqv : q * v = 1 + ε := div_mul_cancel₀ _ hv.ne'
  have hcv : 0 < c * v := by
    dsimp only [c]
    nlinarith only [hmargin, hqv]
  have hc : 0 < c := (mul_pos_iff_of_pos_right hv).mp hcv
  let r := Real.sqrt v
  let s := Real.sqrt c
  let k := max 1 (Real.sqrt q)
  let w := Real.sqrt (n₀ : ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr hv
  have hs : 0 < s := Real.sqrt_pos.mpr hc
  have hk : 1 ≤ k := le_max_left _ _
  have hw : 0 < w := Real.sqrt_pos.mpr (by exact_mod_cast n₀.pos)
  obtain ⟨κ, hκ, herrors⟩ := exists_polymer_error_moment_bound.{u} hd ν β hExp n₀ K H
  obtain ⟨C, hC, habsorb⟩ := exists_phase_absorption_constant r s k κ w hr hs hk hκ hw
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ ω hi hLaw N
  let A := fun z => polymerAccumulatedAverageEnergy hd ν β hExp (fun j => ω j z) N
  let V := fun z => polymerRevealVariation hd ν β hExp (fun j => ω j z) N.val
  let L := fun z => polymerLinearError hd ν β hExp (fun j => ω j z) N n₀ H
  let U := fun z => polymerSquareError hd ν β hExp (fun j => ω j z) N K
  let M := fun z => normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N.val
  let Z := fun z => polymerRevealMaximum hd ν β hExp (fun j => ω j z) N.val
  let F := fun z => Real.sqrt (M z * Z z)
  have hplane := integrable_normalizedPartitionFunctionMax hd ν β hExp P ω hi hLaw N.val
  have hM : Integrable M P := integrable_normalizedPointToPointPartitionFunctionMax hd ν β hExp P ω hi hLaw N.val
  have hZ : Integrable Z P := integrable_polymerRevealMaximum hd ν β hExp P ω hi hLaw N.val
  have hV : Integrable (fun z => Real.sqrt (V z)) P := integrable_sqrt_polymerRevealVariation hd ν β hExp P ω hi hLaw N.val
  have hF : Integrable F P := integrable_sqrt_maxima_product hd ν β hExp P ω hi hLaw N.val
  obtain ⟨hA, hL, hU, _⟩ := herrors Ω P ω hi hLaw N 1 zero_lt_one
  have hfirst : r * (∫ z, Real.sqrt (A z) ∂P) ≤
      (∫ z, Real.sqrt (V z) ∂P) + (∫ z, Real.sqrt |U z| ∂P) := by
    have hpoint (z : Ω) : r * Real.sqrt (A z) ≤ Real.sqrt (V z) + Real.sqrt |U z| :=
      sqrt_truncated_square_bound v (A z) (V z) (U z) hv.le
        (polymerRevealVariation_nonneg hd ν β hExp (fun j => ω j z) N.val)
        (polymer_truncated_square hd ν β hExp (fun j => ω j z) N K)
    have hi' := integral_mono (hA.const_mul r) (hV.add hU) hpoint
    have hadd := integral_add hV hU
    simp only [Pi.add_apply] at hi' hadd
    rw [integral_const_mul, hadd] at hi'
    exact hi'
  have hsecond : s * (∫ z, Real.sqrt (V z) ∂P) ≤
      w * (∫ z, F z ∂P) + k * ((∫ z, Real.sqrt |L z| ∂P) + (∫ z, Real.sqrt |U z| ∂P)) := by
    have hpoint (z : Ω) : s * Real.sqrt (V z) ≤ w * F z + k * (Real.sqrt |L z| + Real.sqrt |U z|) :=
      sqrt_polymer_variation_error_bound hd ν β hExp (fun j => ω j z) N n₀ K H ε hε.le hv hc.le htail
    have hi' := integral_mono (hV.const_mul s) ((hF.const_mul w).add ((hL.add hU).const_mul k)) hpoint
    have hadd := integral_add (hF.const_mul w) ((hL.add hU).const_mul k)
    have herrorsAdd := integral_add hL hU
    simp only [Pi.add_apply] at hi' hadd herrorsAdd
    rw [integral_const_mul, hadd, integral_const_mul, integral_const_mul, herrorsAdd] at hi'
    exact hi'
  have hmax : (∫ z, Z z ∂P) ≤ 24 * (1 + ∫ z, Real.sqrt (V z) ∂P) := by
    obtain ⟨hroot, hdavis⟩ := polymerReveal_davis hd ν β hExp P ω hi hLaw N.val
    have hpoint (z : Ω) : Real.sqrt (1 + V z) ≤ 1 + Real.sqrt (V z) := by
      have h := sqrt_add_le_sum 1 (V z) zero_le_one
        (polymerRevealVariation_nonneg hd ν β hExp (fun j => ω j z) N.val)
      simpa only [Real.sqrt_one] using h
    have hi' := integral_mono hroot ((integrable_const (1 : ℝ)).add hV) hpoint
    have hadd := integral_add (integrable_const (1 : ℝ) (μ := P)) hV
    simp only [Pi.add_apply] at hi' hadd
    rw [hadd] at hi'
    simp only [integral_const, probReal_univ, one_smul] at hi'
    exact hdavis.trans (mul_le_mul_of_nonneg_left hi' (by norm_num))
  have hMone : 1 ≤ ∫ z, M z ∂P := by
    have hi' := integral_mono (integrable_const (1 : ℝ)) hM (fun z =>
      one_le_normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N.val)
    simpa only [integral_const, probReal_univ, one_smul] using hi'
  have herr (t : ℝ) (ht : 0 < t) :
      (∫ z, Real.sqrt |L z| ∂P) + (∫ z, Real.sqrt |U z| ∂P) ≤
        t * (∫ z, Real.sqrt (A z) ∂P) + (κ / t) * (∫ z, M z ∂P) :=
    (herrors Ω P ω hi hLaw N t ht).2.2.2
  have hproduct (t : ℝ) (ht : 0 < t) : (∫ z, F z ∂P) ≤
      t * (∫ z, Z z ∂P) + (1 / (4 * t)) * (∫ z, M z ∂P) :=
    integral_sqrt_maxima_product_young hd ν β hExp P ω hi hLaw N.val t ht
  have hbound := habsorb
    (∫ z, Real.sqrt (A z) ∂P) (∫ z, Real.sqrt (V z) ∂P)
    (w * ∫ z, F z ∂P) (∫ z, Real.sqrt |L z| ∂P) (∫ z, Real.sqrt |U z| ∂P)
    (∫ z, M z ∂P) (∫ z, Z z ∂P) (∫ z, F z ∂P)
    (integral_nonneg (fun z => Real.sqrt_nonneg |L z|)) hMone hfirst hsecond herr hmax le_rfl hproduct
  refine ⟨hplane, hM, ?_⟩
  exact (integral_mono hplane hZ (fun z =>
    planeMax_le_polymerRevealMaximum hd ν β hExp (fun j => ω j z) N.val)).trans hbound

end
end LeanPractice.PathOverlap.Internal
