module

public import LeanPractice.PathOverlap.Internal.IntervalGibbsLimits
import Mathlib.Tactic.Ring

/-! Strict interval deviation probabilities are bounded by the two positive
excesses, first pointwise under the finite Gibbs measure and then in genuine
finite disorder expectation. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem polymer_interval_deviation_le_excess {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (c ε : ℝ) (hε : 0 < ε) :
    (∑ s : WalkSteps d N, if ε < |pathIntervalDisorderAverage hd ω a b ha hab hb s - c|
      then polymerPathProbability hd β ω N s else 0) ≤
      (2 / ε) * ((∑ s : WalkSteps d N, polymerPathProbability hd β ω N s *
          max (pathIntervalDisorderAverage hd ω a b ha hab hb s - (c + ε / 2)) 0) +
        ∑ s : WalkSteps d N, polymerPathProbability hd β ω N s *
          max ((c - ε / 2) - pathIntervalDisorderAverage hd ω a b ha hab hb s) 0) := by
  let p (s : WalkSteps d N) := polymerPathProbability hd β ω N s
  let H (s : WalkSteps d N) := pathIntervalDisorderAverage hd ω a b ha hab hb s
  have hu (x : ℝ) : x - c - ε / 2 = x - (c + ε / 2) := by ring
  have hl (x : ℝ) : c - x - ε / 2 = (c - ε / 2) - x := by ring
  calc
    _ ≤ ∑ s : WalkSteps d N, p s * ((2 / ε) *
        (max (H s - c - ε / 2) 0 + max (c - H s - ε / 2) 0)) := by
      apply Finset.sum_le_sum
      intro s _
      have h := mul_le_mul_of_nonneg_left (strict_abs_deviation_indicator_le (H s) c ε hε)
        (polymerPathProbability_pos hd β ω s).le
      simpa only [mul_ite, mul_one, mul_zero] using h
    _ = _ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [hu, hl]
      change p s * ((2 / ε) * (_ + _)) = (2 / ε) * (p s * _ + p s * _)
      ring

theorem integral_polymer_interval_deviation_le_excess {d N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (hd : 0 < d) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hX : ∀ j, Integrable (X j) P)
    (β : ℝ≥0) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (c ε : ℝ) (hε : 0 < ε) :
    (∫ z, ∑ s : WalkSteps d N,
      if ε < |pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s - c|
      then polymerPathProbability hd β (fun j => X j z) N s else 0 ∂P) ≤
      (2 / ε) * ((∫ z, ∑ s : WalkSteps d N, polymerPathProbability hd β (fun j => X j z) N s *
          max (pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s - (c + ε / 2)) 0 ∂P) +
        ∫ z, ∑ s : WalkSteps d N, polymerPathProbability hd β (fun j => X j z) N s *
          max ((c - ε / 2) - pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s) 0 ∂P) := by
  let U (z : Ω) := ∑ s : WalkSteps d N, polymerPathProbability hd β (fun j => X j z) N s *
    max (pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s - (c + ε / 2)) 0
  let L (z : Ω) := ∑ s : WalkSteps d N, polymerPathProbability hd β (fun j => X j z) N s *
    max ((c - ε / 2) - pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s) 0
  have hUi : Integrable U P := by
    simpa only [sub_zero] using
      integrable_polymer_interval_upper_excess hd P X hX β a b ha hab hb (c + ε / 2) 0
  have hLi : Integrable L P := integrable_polymer_interval_lower_excess hd P X hX β a b ha hab hb (c - ε / 2)
  have hTi := integrable_polymer_interval_deviation_probability hd P X
    (fun j => (hX j).aemeasurable) β a b ha hab hb c ε
  have hUL : Integrable (fun z => U z + L z) P := hUi.add hLi
  have hBi : Integrable (fun z => (2 / ε) * (U z + L z)) P := hUL.const_mul _
  calc
    _ ≤ ∫ z, (2 / ε) * (U z + L z) ∂P := integral_mono hTi hBi fun z =>
      polymer_interval_deviation_le_excess hd β (fun j => X j z) a b ha hab hb c ε hε
    _ = _ := by rw [integral_const_mul, integral_add hUi hLi]

end
end LeanPractice.PathOverlap.Internal
