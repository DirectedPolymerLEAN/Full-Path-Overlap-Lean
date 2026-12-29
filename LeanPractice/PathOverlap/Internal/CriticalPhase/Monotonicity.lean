module

public import LeanPractice.PathOverlap.Internal.CriticalPhase.Dichotomy
import LeanPractice.PathOverlap.Internal.CriticalPhase.ClippedPartition

/-!
# Weak disorder at lower admissible inverse temperatures

A zero limit at the lower inverse temperature forces the clipped expectations
to tend to zero. A positive limit at the higher inverse temperature would
give a strictly positive limit for these expectations, contradicting their
finite-volume order. Only the canonical field is needed here.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace LeanPractice.PathOverlap.Internal.CriticalPhase
public section

theorem canonical_weak_of_lt {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {s t : ℝ≥0} (hst : s < t)
    (es : Integrable (fun x : ℝ => Real.exp ((s : ℝ) * x)) ν)
    (et : Integrable (fun x : ℝ => Real.exp ((t : ℝ) * x)) ν) :
    let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
    let Y := fun j (η : ℕ+ × LatticeSite d → ℝ) => η j
    WeakDisorder hd ν t et Q Y → WeakDisorder hd ν s es Q Y := by
  intro Q Y hw
  rcases canonical_dichotomy hd ν s es with H | hs
  · exact H
  exfalso
  let L (η : ℕ+ × LatticeSite d → ℝ) := limUnder atTop (normalizedPartitionFunction hd ν t et η)
  have hL : ∀ᵐ η ∂Q, 0 < min 1 (L η) ∧
      Tendsto (normalizedPartitionFunction hd ν t et η) atTop (𝓝 (L η)) := by
    filter_upwards [hw] with η hη
    obtain ⟨l, hl, ht⟩ := hη
    change Tendsto (normalizedPartitionFunction hd ν t et η) atTop (𝓝 l) at ht
    have he : L η = l := ht.limUnder_eq
    rw [he]
    exact ⟨lt_min zero_lt_one hl, ht⟩
  have hi := canonical_disorder_iIndepFun d ν
  have hl := canonical_disorder_identDistrib d ν
  obtain ⟨hint, ht⟩ := tendsto_integral_min_one_partition hd ν Q Y hi hl t et L
    (hL.mono fun _ h => h.2)
  have hzero := (tendsto_integral_min_one_partition hd ν Q Y hi hl s es (fun _ => 0) hs).2
  have hle := le_of_tendsto_of_tendsto' ht hzero
    (integral_min_one_partition_le hd ν Q Y hi hl (fun j => measurable_pi_apply j) hst es et)
  rw [min_eq_right zero_le_one, integral_zero] at hle
  have hn : 0 ≤ᵐ[Q] (fun η => min 1 (L η)) := hL.mono fun _ h => h.1.le
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hint).mp
    (hle.antisymm (integral_nonneg_of_ae hn))
  obtain ⟨η, hη, heη⟩ := (hL.and he).exists
  exact hη.1.ne' heη

end
end LeanPractice.PathOverlap.Internal.CriticalPhase
