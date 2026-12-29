module

public import LeanPractice.PathOverlap.Frozen.Revised.PolymerVisitProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import LeanPractice.PathOverlap.Internal.ConditionalSite.Visits
import LeanPractice.PathOverlap.Internal.ConditionalSite.Resampling

/-! Conditioning on a site visited by a sampled polymer path. -/

open MeasureTheory ProbabilityTheory
open scoped Classical NNReal
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem polymerVisitProbability_conditional_site_law : (
∀ (d : ℕ) (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (β : ℝ≥0) (_hβ : 0 < β) (N k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) (x : LatticeSite d),
  let j := ((⟨k, Nat.lt_of_lt_of_le Nat.zero_lt_one hk.1⟩ : ℕ+), x)
  let v := fun η => polymerVisitProbability hd β η k hk x
  let q := fun η t => v (Function.update η j t)
  let α := fun η => q η 0
  let m := fun η => ∫ t, q η t ∂ν
  let w := fun a t : ℝ => Real.exp ((β : ℝ) * t) / (1 - a + a * Real.exp ((β : ℝ) * t))
  (∀ η, α η = 0 ∧ ∀ t, q η t = 0) ∨
    ((∀ η, 0 < α η ∧ α η ≤ 1 ∧ Integrable (q η) ν ∧ 0 < m η ∧
       Integrable (w (α η)) ν ∧ 0 < (∫ t, w (α η) t ∂ν) ∧
       (∀ t, q η t / m η = w (α η) t / (∫ r, w (α η) r ∂ν)) ∧
       (∫ t, q η t / m η ∂ν) = 1) ∧
     ∀ (B : Set ℝ), MeasurableSet B →
       let K := fun η => ∫ t in B, q η t / m η ∂ν
       Measurable K ∧
         ∀ (A : Set ((ℕ+ × LatticeSite d) → ℝ)), MeasurableSet A →
           let ξ := fun z l => ω l z
           let outside := fun z => Function.update (ξ z) j 0
           (∫ z, if outside z ∈ A ∧ ω j z ∈ B then v (ξ z) else 0 ∂P) =
             ∫ z, if outside z ∈ A then v (ξ z) * K (outside z) else 0 ∂P)
) := by
  intro d hd ν hν Ω mΩ P hP ω hi hl β _hβ N k hk x j v q α m w
  rcases ConditionalSite.visit_dichotomy hd β k hk x with hzero | hpos
  · exact Or.inl fun η => ⟨hzero _, fun t => hzero _⟩
  right
  have hpoint (η : ℕ+ × LatticeSite d → ℝ) :
      0 < α η ∧ α η ≤ 1 ∧ Integrable (q η) ν ∧ 0 < m η ∧
      Integrable (w (α η)) ν ∧ 0 < (∫ t, w (α η) t ∂ν) ∧
      (∀ t, q η t / m η = w (α η) t / (∫ r, w (α η) r ∂ν)) ∧
      (∫ t, q η t / m η ∂ν) = 1 := by
    have ha : 0 < α η ∧ α η ≤ 1 :=
      ⟨hpos _, polymerVisitProbability_le_one hd β _ k hk x⟩
    have he : q η = fun t => α η * w (α η) t := by
      funext t
      dsimp only [w]
      rw [← mul_div_assoc]
      exact polymerVisitProbability_update_site hd β η k hk x t
    refine ⟨ha.1, ha.2, ?_⟩
    dsimp only [m]
    rw [he]
    exact ConditionalSite.normalized_visit ν β ha
  have hv : Measurable v :=
    measurable_polymerVisitProbability hd β (fun l => measurable_pi_apply l) k hk x
  have hb (η) : 0 ≤ v η ∧ v η ≤ 1 :=
    ⟨polymerVisitProbability_nonneg hd β η k hk x, polymerVisitProbability_le_one hd β η k hk x⟩
  exact ⟨hpoint, ConditionalSite.integral_exterior_test ν P ω hi hl j hv hb
    (fun η => (hpoint η).2.2.2.1)⟩

end
end LeanPractice.PathOverlap.Internal
