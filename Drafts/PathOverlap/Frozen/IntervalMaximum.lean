-- FROZEN_ANCHOR_PREFIX_BEGIN
module
import Drafts.PathOverlap.Providers.IntervalMaximum

public import LeanPractice.PathOverlap.Frozen.Revised.IntervalPerturbedPartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.OriginalFiniteFreeEnergy
public import Mathlib.Analysis.Real.Sqrt

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical NNReal
universe u
namespace LeanPractice.PathOverlap
public section

theorem expected_max_interval_log_ratio_error_le : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hexp : ∃ c : ℝ, 0 < c ∧ Integrable (fun x : ℝ => Real.exp (c * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (β γ : AdmissibleTemperature ν),
  ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (N : ℕ+),
      let B : ℝ≥0 := ⟨β.val, β.property.1.le⟩
      let f := originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw
      let error : Ω → ℝ := fun z => sSup {q : ℝ |
        ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
          let m : ℕ+ := ⟨(Finset.Icc a b).card,
            Finset.card_pos.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩⟩
          q = |Real.log
            (intervalPerturbedPartitionFunction (N := N.val) hd B
              (fun j => ω j z) a b ha hab hb (γ.val - β.val) /
             partitionFunction hd B (fun j => ω j z) N.val) -
            (m.val : ℝ) * (f m γ - f m β)|}
      Integrable error P ∧
        (∫ z, error z ∂P) ≤ C * Real.sqrt ((N.val : ℝ) * Real.log ((N.val : ℝ) + 1))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.expected_max_interval_log_ratio_error_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
