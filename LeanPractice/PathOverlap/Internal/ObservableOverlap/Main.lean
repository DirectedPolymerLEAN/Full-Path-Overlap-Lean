module

public import LeanPractice.PathOverlap.Internal.ObservableOverlap.IntervalLower
public import LeanPractice.PathOverlap.Internal.ObservableOverlap.Asymptotics
public import LeanPractice.PathOverlap.PolymerModel

/-!
# The exact approved general-observable overlap criterion

The statement is the exact author-approved corollary interface. All scalar,
representation and ordinary-integrability inputs are produced by the lower
chain; Upper and Asymptotics prove the positive-part comparison and fixed-
parameter finite-supremum/limsup passage. The registered provider declares its
own exact export and consumes this below-anchor core theorem.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal.ObservableOverlap
public section

theorem small_conditional_overlap_probability_polynomial_bound_of_path_observable_core : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ t : ℝ, 0 < t ∧
    Integrable (fun x : ℝ => Real.exp (t * |x|)) ν)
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
) :=
by
  intro ν _ _hmean _hsecond _hexp d hd β β₀ Y g hg hInt m_g κ hκ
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
end LeanPractice.PathOverlap.Internal.ObservableOverlap
