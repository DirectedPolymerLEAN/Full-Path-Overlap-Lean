module
public import LeanPractice.PathOverlap.Internal.SmallVisitIntegration

/-! The approved Lemma 2.2, using the actual one-site law and its infinite exponential moment. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap.Internal
public section
theorem small_visit_probability_disorder_bound : (
∀ (d : ℕ) (hd : 0 < d)
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν),
  ∀ (β : ℝ≥0) (hβ : 0 < β)
    (hInfinite : annealedFreeEnergy ν β = ⊤) (K : ℝ),
  ∃ εK : ℝ → ℝ,
    Tendsto εK (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∀ (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1)
      (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N),
    let kp : ℕ+ := ⟨k, Nat.lt_of_lt_of_le Nat.zero_lt_one hk.1⟩
    (∫ z, (∑ s : WalkSteps d N,
      if ω (kp, walkPositionAt hd s k hk.2) z ≤ K ∧
          polymerVisitProbability hd β (fun j => ω j z) k hk
            (walkPositionAt hd s k hk.2) ≤ u
      then polymerPathProbability hd β (fun j => ω j z) N s
      else 0) ∂P) ≤ εK u
) := by
  intro d hd ν hν Ω mΩ P hP ω hIndep hLaw β hβ hInfinite K
  let εK (u : ℝ) := 2 * max (Real.exp ((β : ℝ) * K)) 1 /
    (∫ x, regularizedExponential β u x ∂ν)
  refine ⟨εK, ?_, ?_⟩
  · have ht := (tendsto_inv_atTop_zero.comp
      (integral_regularizedExponential_tendsto_atTop ν β hInfinite)).const_mul
        (2 * max (Real.exp ((β : ℝ) * K)) 1)
    change Tendsto (fun u : ℝ => 2 * max (Real.exp ((β : ℝ) * K)) 1 *
      (∫ x, regularizedExponential β u x ∂ν)⁻¹) (𝓝[>] 0)
      (𝓝 (2 * max (Real.exp ((β : ℝ) * K)) 1 * 0)) at ht
    simpa only [εK, div_eq_mul_inv, mul_zero] using ht
  · intro u hu N hN k hk
    exact integral_sampledSmallVisitMass_le hd ν P ω hIndep hLaw β K hu k hk
end
end LeanPractice.PathOverlap.Internal
