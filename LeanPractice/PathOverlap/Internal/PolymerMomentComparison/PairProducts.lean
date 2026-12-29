module

public import LeanPractice.PathOverlap.Internal.PolymerMomentComparison.PairIndependence

/-! Finite integrable pair products factor across separated coordinate blocks.
The conditional block-integrability premises are supplied by the actual scalar
first and second moments at every later model application. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.PolymerMomentComparison
public section

theorem integral_prod_pairs {ι J Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : J → Ω → ℝ)
    (hY : ∀ q, AEMeasurable (Y q) P) (hI : iIndepFun Y P)
    (A B : ι → J)
    (hsep : ∀ i j, i ≠ j → A i ≠ A j ∧ A i ≠ B j ∧ B i ≠ A j ∧ B i ≠ B j)
    (s : Finset ι)
    (hblock : ∀ i ∈ s, Integrable (fun z => Y (A i) z * Y (B i) z) P) :
    Integrable (fun z => ∏ j ∈ s, Y (A j) z * Y (B j) z) P ∧
      (∫ z, ∏ j ∈ s, Y (A j) z * Y (B j) z ∂P) =
        ∏ j ∈ s, ∫ z, Y (A j) z * Y (B j) z ∂P := by
  classical
  revert hblock
  induction s using Finset.cons_induction with
  | empty =>
    intro _
    constructor
    · simpa only [Finset.prod_empty] using (integrable_const (1 : ℝ))
    · simp
  | cons i s hi ih =>
    intro hblock
    have hbi := hblock i (by simp)
    obtain ⟨hint, hval⟩ := ih (fun j hj => hblock j (by simp [hj]))
    have hind := pair_independent_prod P Y hY hI A B hsep i s hi
    constructor
    · have h := hind.integrable_mul hbi hint
      simpa only [Finset.prod_cons, Pi.mul_def] using h
    · simp only [Finset.prod_cons]
      rw [hind.integral_fun_mul_eq_mul_integral hbi.aestronglyMeasurable
        hint.aestronglyMeasurable, hval]

end
end LeanPractice.PathOverlap.Internal.PolymerMomentComparison
