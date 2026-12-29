module

public import LeanPractice.PathOverlap.Internal.SmallVisitIntegration

/-! The actual full-horizon overlap is an integrable [0,1]-valued random variable,
including disorder fields that are only almost-everywhere measurable. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section
universe u

theorem expected_full_overlap_integrable_and_bounds {d : ℕ} {Ω : Type u}
    [MeasurableSpace Ω] (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (X j) id P ν) (β : ℝ≥0) (N : ℕ+) :
    let R := fun z => expectedIntervalOverlap (N := N.val) hd β (fun j => X j z)
      1 N.val (Nat.le_refl 1) (Nat.succ_le_of_lt N.property) (Nat.le_refl N.val)
    Integrable R P ∧ 0 ≤ (∫ z, R z ∂P) ∧ (∫ z, R z ∂P) ≤ 1 := by
  dsimp only
  have hmeas := (measurable_expectedIntervalOverlap hd β (fun j => measurable_pi_apply j)
      1 N.val (Nat.le_refl 1) (Nat.succ_le_of_lt N.property) (Nat.le_refl N.val)).comp_aemeasurable
      (aemeasurable_pi_iff.2 (fun j => (hLaw j).aemeasurable_fst))
  have hnonneg (z : Ω) := expectedIntervalOverlap_nonneg hd β (fun j => X j z)
    1 N.val (Nat.le_refl 1) (Nat.succ_le_of_lt N.property) (Nat.le_refl N.val)
  have hone (z : Ω) := expectedIntervalOverlap_le_one hd β (fun j => X j z)
    1 N.val (Nat.le_refl 1) (Nat.succ_le_of_lt N.property) (Nat.le_refl N.val)
  have hint := integrable_of_zero_le_le_one (P := P) hmeas (fun z => ⟨hnonneg z, hone z⟩)
  refine ⟨hint, integral_nonneg hnonneg, ?_⟩
  simpa only [integral_const, probReal_univ, one_smul, Function.comp_def] using
    integral_mono hint (integrable_const (1 : ℝ)) hone

end
end LeanPractice.PathOverlap.Internal
