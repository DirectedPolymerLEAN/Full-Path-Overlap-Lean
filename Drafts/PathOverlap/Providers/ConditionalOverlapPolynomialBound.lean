module

public import LeanPractice.PathOverlap.Internal.ConditionalOverlapPolynomialLimit
public import LeanPractice.PathOverlap.Internal.ConditionalOverlapParameters
public import LeanPractice.PathOverlap.Internal.IidFreeEnergy

/-! Exact polynomial conditional-overlap theorem, with arbitrary AE iid realizations. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem small_conditional_overlap_probability_polynomial_bound : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ t : ℝ, 0 < t ∧
    Integrable (fun x : ℝ => Real.exp (t * |x|)) ν)
  (d : ℕ) (hd : 0 < d)
  (β : AdmissibleTemperature ν)
  (hβ : β.val ∈ interior (integrableExpSet id ν))
  (hF : normalizedFreeEnergy hd ν hmean hsecond hexp β < 0),
  let β₀ : ℝ≥0 := ⟨β.val, le_of_lt β.property.1⟩
  ∃ (a C : ℝ), a ∈ Ioo (0 : ℝ) 1 ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (η₀ : ℝ) (hη : η₀ ∈ Ioc (0 : ℝ) 1)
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
  intro ν _ hmean hsecond hexp d hd β hβ hF
  intro b0
  let G : ℝ := deriv (cgf id ν) β.val -
    originalFreeEnergyRightDerivative hd ν hmean hsecond hexp β hβ
  have hG : 0 < G := strict_named_free_energy_derivative_gap ν hmean hsecond hexp d hd β hβ hF
  obtain ⟨a, ha, K, hK, hscalar⟩ := exists_conditional_overlap_parameters ν hexp β hβ
    (div_pos hG (by norm_num : (0 : ℝ) < 4))
  refine ⟨a, (4 / G) * 2 ^ a * K, ha, ?_⟩
  intro Ω _ P _ ω hIndep hLaw η hη δ hδ
  let Ξ := (ℕ+ × LatticeSite d) → ℝ
  let Q : Measure Ξ := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  letI : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  let X : (ℕ+ × LatticeSite d) → Ξ → ℝ := fun j z => z j
  have hXi : iIndepFun X Q := canonical_disorder_iIndepFun d ν
  have hXlaw : ∀ j, IdentDistrib (X j) id Q ν := canonical_disorder_identDistrib d ν
  have hCanonical := conditional_overlap_polynomial_bound_of_measurable
    ν hmean hsecond hexp d hd β hβ ha hK hG rfl hscalar Ξ Q X
    (fun j => measurable_pi_apply j) hXi hXlaw η hη δ hδ
  have hdist := identDistrib_iid_common_law ν P Q ω X hIndep hXi hLaw hXlaw
  have heq (N : ℕ+) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val) :
      (∫ z, smallConditionalOverlapMass hd b0 (fun k => ω k z) i j hi hij hj δ ∂P) =
      ∫ z, smallConditionalOverlapMass hd b0 (fun k => X k z) i j hi hij hj δ ∂Q := by
    have h := (hdist.comp (measurable_smallConditionalOverlapMass hd b0 i j hi hij hj δ)).integral_eq
    simpa only [Function.comp_def] using h
  change limsup (fun N : ℕ+ => sSup {q : ℝ |
    ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
      η * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧
      q = ∫ z, smallConditionalOverlapMass hd b0 (fun k => ω k z) i j hi hij hj δ ∂P})
    atTop ≤ ((4 / G) * 2 ^ a * K) * δ ^ a
  simp_rw [heq]
  exact hCanonical

end
end LeanPractice.PathOverlap.Internal
