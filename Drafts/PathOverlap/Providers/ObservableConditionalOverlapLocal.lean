module

public import LeanPractice.PathOverlap.Frozen.Revised.PathIntervalDisorderAverage
public import LeanPractice.PathOverlap.Frozen.Revised.ConditionalOverlap
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedDisorderWeight
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import LeanPractice.PathOverlap.Internal.ObservableOverlap.IntervalLower
import LeanPractice.PathOverlap.Internal.ObservableOverlap.Asymptotics

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

open Internal Internal.ObservableOverlap

theorem Internal.small_conditional_overlap_probability_polynomial_bound_of_integrable_path_observable : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (d : ℕ) (hd : 0 < d) (β : AdmissibleTemperature ν),
  let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  let Y : ℝ → ℝ := normalizedDisorderWeight ν β₀ β.property.2
  ∀ (g : ℝ → ℝ) (hg : Measurable g)
    (hInt : Integrable (fun x : ℝ => (1 + Y x) * |g x|) ν),
  let m_g : ℝ := ∫ x, Y x * g x ∂ν
  ∀ (κ : ℝ) (hκ : 0 < κ),
  ∃ (a C : ℝ), a ∈ Ioo (0 : ℝ) 1 ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (_hIndep : iIndepFun ω P)
    (_hLaw : ∀ j, IdentDistrib (ω j) id P ν),
    (∀ (η₀ : ℝ), η₀ ∈ Ioc (0 : ℝ) 1 →
      Tendsto
        (fun N : ℕ+ => sSup {q : ℝ |
          ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
            η₀ * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧
            q = ∫ z, ∑ s : WalkSteps d N.val,
              polymerPathProbability hd β₀ (fun k => ω k z) N.val s *
                max (pathIntervalDisorderAverage hd
                  (fun k => g (ω k z)) i j hi hij hj s - m_g + κ) 0 ∂P})
        atTop (𝓝 (0 : ℝ))) →
    ∀ (η₀ : ℝ) (hη : η₀ ∈ Ioc (0 : ℝ) 1)
      (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1),
      limsup
        (fun N : ℕ+ => sSup {q : ℝ |
          ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
            η₀ * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧
            q = ∫ z, ∑ s : WalkSteps d N.val,
              if conditionalOverlap hd β₀ (fun k => ω k z) i j hi hij hj s ≤ δ then
                polymerPathProbability hd β₀ (fun k => ω k z) N.val s
              else 0 ∂P})
        atTop ≤ C * δ ^ a
) := by
  intro ν _ d hd β β₀ Y g hg hInt m_g κ hκ
  obtain ⟨a, ha, K, _hK, hlower⟩ := exists_observable_interval_lower_parameters ν β₀
    β.property.1 β.property.2 g hg hInt (half_pos hκ)
  refine ⟨a, (4 / (2 * κ)) * 2 ^ a * K, ha, ?_⟩
  intro Ω instΩ P instP ω hIndep hLaw hpath η₀ hη δ hδ
  have hgInt := integrable_observable_of_normalized_weighted_integrable
    ν β₀ β.property.2 g hg hInt
  have hG (k : ℕ+ × LatticeSite d) : Integrable (fun z => g (ω k z)) P :=
    ((hLaw k).comp hg).integrable_iff.mpr hgInt
  have hLower (N : ℕ+) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val) :=
    (hlower P hd ω hIndep hLaw i j hi hij hj δ hδ.1).2
  have h := conditional_overlap_polynomial_bound_of_observable_lower P hd β₀ ω
    (fun k => (hLaw k).aemeasurable_fst) g hG m_g κ hκ ha.1.le
    η₀ hη δ hδ hLower (hpath η₀ hη)
  simpa only [smallConditionalOverlapMass] using h
end
end LeanPractice.PathOverlap
