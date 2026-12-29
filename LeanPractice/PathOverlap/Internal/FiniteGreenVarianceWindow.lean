module

public import LeanPractice.PathOverlap.Internal.TruncatedSquareMoments
public import LeanPractice.PathOverlap.Internal.FiniteWalkKernels
public import LeanPractice.PathOverlap.NormalizedDisorder
public import Mathlib.Data.PNat.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! The strict chi G threshold is attained by finite square and Green cutoffs. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal
namespace LeanPractice.PathOverlap.Internal
public section

theorem walkCollisionProbability_nonneg {d : ℕ} (hd : 0 < d) (n : ℕ) :
    0 ≤ walkCollisionProbability hd n := by
  rw [walkCollisionProbability_eq_return_coeff]
  exact finiteKernel_pow_nonneg _ (simpleWalkKernel_nonneg hd) _ _

@[expose] noncomputable def finiteCollisionGreen {d : ℕ} (hd : 0 < d) (n₀ : ℕ+) : ℝ :=
  ∑ j ∈ Finset.Icc (1 : ℕ+) n₀, walkCollisionProbability hd (j : ℕ)

theorem finiteCollisionGreen_nonneg {d : ℕ} (hd : 0 < d) (n₀ : ℕ+) :
    0 ≤ finiteCollisionGreen hd n₀ :=
  Finset.sum_nonneg (fun j _ => walkCollisionProbability_nonneg hd j)

theorem walkCollisionGreenFunction_eq_iSup_finite {d : ℕ} (hd : 0 < d) :
    walkCollisionGreenFunction hd =
      ⨆ n₀ : ℕ+, ENNReal.ofReal (finiteCollisionGreen hd n₀) := by
  classical
  have hc (s : Finset ℕ+) : ∃ n₀ : ℕ+, s ⊆ Finset.Icc (1 : ℕ+) n₀ := by
    refine ⟨s.sup id, ?_⟩
    intro j hj
    apply Finset.mem_Icc.mpr
    refine ⟨?_, ?_⟩
    · change (⊥ : ℕ+) ≤ j
      exact bot_le
    · exact Finset.le_sup (f := id) hj
  unfold walkCollisionGreenFunction
  rw [ENNReal.tsum_eq_iSup_sum' (fun n₀ : ℕ+ => Finset.Icc (1 : ℕ+) n₀) hc]
  congr 1
  funext n₀
  exact (ENNReal.ofReal_sum_of_nonneg (s := Finset.Icc (1 : ℕ+) n₀)
    (f := fun j : ℕ+ => walkCollisionProbability hd (j : ℕ))
    (fun j _ => walkCollisionProbability_nonneg hd (j : ℕ))).symm

theorem measurable_normalizedWeightDefect
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν) :
    Measurable (fun y => normalizedDisorderWeight ν β hExp y - 1) := by
  exact (((measurable_id.const_mul (β : ℝ)).sub_const (cgf id ν (β : ℝ))).exp).sub_const 1

theorem normalizedDisorderWeightVariance_eq_iSup_truncated
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν) :
    normalizedDisorderWeightVariance ν β hExp =
      ⨆ K : ℕ, ENNReal.ofReal
        (∫ y, truncatedSquare (fun z => normalizedDisorderWeight ν β hExp z - 1) K y ∂ν) :=
  lintegral_square_eq_iSup_truncated ν (measurable_normalizedWeightDefect ν β hExp)

theorem exists_finite_green_variance_window
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    {d : ℕ} (hd : 0 < d)
    (hχG : 1 < normalizedDisorderWeightVariance ν β hExp * walkCollisionGreenFunction hd) :
    ∃ (K : ℕ) (n₀ : ℕ+),
      0 < (∫ y, truncatedSquare (fun z => normalizedDisorderWeight ν β hExp z - 1) K y ∂ν) ∧
      1 < finiteCollisionGreen hd n₀ *
        (∫ y, truncatedSquare (fun z => normalizedDisorderWeight ν β hExp z - 1) K y ∂ν) := by
  rw [normalizedDisorderWeightVariance_eq_iSup_truncated,
    walkCollisionGreenFunction_eq_iSup_finite, ENNReal.iSup_mul] at hχG
  simp_rw [ENNReal.mul_iSup] at hχG
  obtain ⟨K, hK⟩ := lt_iSup_iff.mp hχG
  obtain ⟨n₀, hKn⟩ := lt_iSup_iff.mp hK
  let v : ℝ := ∫ y, truncatedSquare (fun z => normalizedDisorderWeight ν β hExp z - 1) K y ∂ν
  have hv0 : 0 ≤ v := integral_truncatedSquare_nonneg ν _ K
  have hprod : 1 < v * finiteCollisionGreen hd n₀ := by
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [ENNReal.ofReal_mul hv0, ENNReal.ofReal_one]
    exact hKn
  refine ⟨K, n₀, ?_, ?_⟩
  · exact pos_of_mul_pos_left (zero_lt_one.trans hprod) (finiteCollisionGreen_nonneg hd n₀)
  · simpa only [mul_comm] using hprod

end
end LeanPractice.PathOverlap.Internal
