module

public import Drafts.PathOverlap.Frozen.StrongDisorderShortBlockTail
public import Drafts.PathOverlap.Frozen.FiniteBlockFreeEnergyCriterion
import Drafts.PathOverlap.Frozen.LibraryNormalizedPointToPlanePartitionFunctionComparison
import LeanPractice.PathOverlap.Internal.NegativeFreeEnergyStrongDisorder
import DirectedPolymer.Frozen.ShortBlockTails.SimpleSymmetricSquareRoot

/-!
Dimension at least three in the forward implication of prop:supercritical-gap.
The logarithmic tail is proved for the paper's partition function. Apply the
pinned DirectedPolymer square-root estimate at time zero and the origin, then
return to the paper's finite-block criterion. See sec:phase, the paragraph
following the proof of eq:phase-short-block-tail.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
universe u

namespace LeanPractice.PathOverlap.Internal

/-- The comparison preserves the strict inequality as the threshold is positive. -/
private theorem transfer_tail {u z : ℝ} (hu : 0 < u) (hz : u < z) :
    ENNReal.ofReal u < ENNReal.ofReal z :=
  (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.le).2 hz

public section

theorem normalized_free_energy_neg_of_strong_disorder_of_three_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (d : ℕ) (hd : 0 < d) (hd3 : 3 ≤ d) (β : AdmissibleTemperature ν)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (hS : StrongDisorder hd ν ⟨β.val, β.property.1.le⟩ β.property.2 P ω) :
    normalizedFreeEnergy hd ν hmean hsecond hexp β < 0 := by
  let D : ℕ+ := ⟨d, hd⟩
  let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  have hExp : Integrable (fun t : ℝ => Real.exp ((b : ℝ) * t)) ν := β.property.2
  have hcompare (η : Ω) (n : ℕ) :=
    library_normalizedPointToPlanePartitionFunction_eq_normalizedPartitionFunction
      (d := D) ν b hExp (fun j => ω j η) n
  have htail : DirectedPolymer.HasLogarithmicShortBlockTail
      (DirectedPolymer.simpleSymmetricStepDistribution D) ν b hExp P ω := by
    intro ρ hρ
    obtain ⟨C, hC, U, hU, h⟩ :=
      LeanPractice.PathOverlap.short_block_tail_of_strong_disorder.{u}
        ν hmean hsecond hexp d hd hd3 β ρ hρ
    refine ⟨C, hC, U, hU, ?_⟩
    intro t ht
    obtain ⟨s, hs, hp⟩ := h Ω P ω hIndep hLaw hS t ht
    refine ⟨s, hs, hp.trans (measure_mono ?_)⟩
    intro η hη
    simp only [Set.mem_ofPred_eq, hcompare]
    exact transfer_tail (zero_lt_one.trans_le (hU.le.trans ht)) hη
  obtain ⟨N, hN⟩ :=
    DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail
      (d := D) ν b hExp P ω hIndep hLaw htail
  have hreal (η : Ω) : (DirectedPolymer.normalizedPointToPlanePartitionFunction
      (DirectedPolymer.simpleSymmetricStepDistribution D) ν b hExp (fun j => ω j η)
      0 N.val (Nat.zero_le _) 0).toReal =
        normalizedPartitionFunction hd ν b hExp (fun j => ω j η) N.val := by
    rw [hcompare]
    exact ENNReal.toReal_ofReal (normalizedPartitionFunction_pos hd ν b hExp _ _).le
  simp only [hreal] at hN
  have hgap := LeanPractice.PathOverlap.normalized_free_energy_le_of_small_sqrt_moment
    ν hmean hsecond hexp d hd β Ω P ω hIndep hLaw N hN
  exact hgap.trans_lt (div_neg_of_neg_of_pos
    (neg_neg_of_pos (Real.log_pos (by norm_num))) (Nat.cast_pos.mpr N.property))

end
end LeanPractice.PathOverlap.Internal
