module

public import LeanPractice.PathOverlap.Internal.PathDisorderConvergence

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

/-- The complete approved joint lemma: the upper excess has no ordinary
 differentiability premise; that premise belongs only to the second clause. -/
theorem path_interval_disorder_upper_and_concentration : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (β : AdmissibleTemperature ν)
  (hβ : β.val ∈ interior (integrableExpSet id ν))
  (η₀ : ℝ) (hη₀ : η₀ ∈ Ioc (0 : ℝ) 1)
  (ε : ℝ) (hε : 0 < ε),
  let f : AdmissibleTemperature ν → ℝ :=
    originalFreeEnergy hd ν hmean hsecond hexp
  let r : ℝ := originalFreeEnergyRightDerivative hd ν hmean hsecond hexp β hβ
  Tendsto
    (fun N : ℕ+ => sSup {q : ℝ |
      ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
        η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧
        q = ∫ z, ∑ s : WalkSteps d N.val,
          polymerPathProbability hd (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0)
            (fun j => ω j z) N.val s *
          max (pathIntervalDisorderAverage hd (fun j => ω j z) a b ha hab hb s
            - r - ε) 0 ∂P})
    atTop (𝓝 (0 : ℝ)) ∧
  ∀ f' : ℝ,
    Tendsto
        (fun t : AdmissibleTemperature ν =>
          (f t - f β) / (t.val - β.val))
        (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[≠] β.val))
        (𝓝 f') →
    Tendsto
      (fun N : ℕ+ => sSup {q : ℝ |
        ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
          η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧
          q = ∫ z, ∑ s : WalkSteps d N.val,
            if ε < |pathIntervalDisorderAverage hd (fun j => ω j z) a b ha hab hb s
                - f'| then
              polymerPathProbability hd (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0)
                (fun j => ω j z) N.val s
            else 0 ∂P})
      atTop (𝓝 (0 : ℝ))
) := by
  intro ν _ hmean hsecond hexp d hd Ω _ P _ ω hi hl β hβ η hη ε hε
  intro f r
  constructor
  · exact path_interval_upper_excess_tendsto hd ν hmean hsecond hexp P ω hi hl β hβ η hη ε hε
  · intro f' hquot
    exact path_interval_deviation_tendsto hd ν hmean hsecond hexp P ω hi hl β hβ f' hquot η hη ε hε

end
end LeanPractice.PathOverlap.Internal
