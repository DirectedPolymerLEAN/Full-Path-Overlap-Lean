module

public import LeanPractice.PathOverlap.Internal.PolymerMomentComparison.WeightedMoment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A finite average of normalized path densities. Jensen supplies integrability
of every weighted term; the exact finite identity supplies the full higher
moment and its integral, without a separate bound on the polymer square. -/

open MeasureTheory
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.PolymerMomentComparison
public section

theorem finite_density_moment {S Ω : Type*} [Fintype S] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : S → Ω → ℝ) (W : Ω → ℝ)
    (c : ℝ) (hc : 0 < c)
    (hD : ∀ s z, 0 ≤ D s z) (hDi : ∀ s, Integrable (D s) P)
    (hDm : ∀ s, (∫ z, D s z ∂P) = 1)
    (hW : ∀ z, 0 < W z) (hWa : ∀ z, W z = (∑ s, D s z) / c)
    (hDW : ∀ s, Integrable (fun z => D s z * W z) P)
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    Integrable (fun z => Real.rpow (W z) (1 + γ)) P ∧
      (∫ z, Real.rpow (W z) (1 + γ) ∂P) ≤
        (∑ s, Real.rpow (∫ z, D s z * W z ∂P) γ) / c := by
  have hterms (s : S) := integrable_weighted_rpow_le P (D s) W
    (hD s) (hDi s) (hDm s) (fun z => (hW z).le) (hDW s) γ hγ hγ1
  have heq (z : Ω) : Real.rpow (W z) (1 + γ) =
      (∑ s, D s z * Real.rpow (W z) γ) / c := by
    calc
      Real.rpow (W z) (1 + γ) = W z * Real.rpow (W z) γ := by
        simpa only [Real.rpow_eq_pow, Real.rpow_one] using
          (Real.rpow_add (hW z) (1 : ℝ) γ)
      _ = ((∑ s, D s z) / c) * Real.rpow (W z) γ :=
        congrArg (fun r : ℝ => r * Real.rpow (W z) γ) (hWa z)
      _ = (∑ s, D s z * Real.rpow (W z) γ) / c := by
        rw [div_mul_eq_mul_div, Finset.sum_mul]
  have hint : Integrable (fun z => (∑ s, D s z * Real.rpow (W z) γ) / c) P :=
    (integrable_finsetSum _ (fun s _ => (hterms s).1)).div_const c
  constructor
  · exact hint.congr (.of_forall fun z => (heq z).symm)
  · calc
      (∫ z, Real.rpow (W z) (1 + γ) ∂P) =
          (∑ s, ∫ z, D s z * Real.rpow (W z) γ ∂P) / c := by
        rw [integral_congr_ae (.of_forall heq), integral_div,
          integral_finsetSum _ (fun s _ => (hterms s).1)]
      _ ≤ (∑ s, Real.rpow (∫ z, D s z * W z ∂P) γ) / c :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun s _ => (hterms s).2) hc.le

end
end LeanPractice.PathOverlap.Internal.PolymerMomentComparison
