module

public import LeanPractice.PathOverlap.Internal.ClippingAlmostSure
public import LeanPractice.PathOverlap.Internal.CenteringConvergence

/-! Almost-sure and L1 convergence of the original normalized logarithm about its own mean. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal

public section

theorem centered_log_partition_average_converges {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (hβ : 0 < (β : ℝ))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (a : ℝ) (ha : 0 < a)
    (he : Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hl : ∀ j, IdentDistrib (X j) id P ν)
    (hlog : ∀ n : ℕ, 0 < n →
      Integrable (fun z => Real.log (partitionFunction hd β (fun j => X j z) n)) P) :
    let H (n : ℕ) (z : Ω) := Real.log (partitionFunction hd β (fun j => X j z) n) / (n : ℝ)
    (∀ᵐ z ∂P, Tendsto (fun n => H n z - ∫ w, H n w ∂P) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∫ z, |H n z - ∫ w, H n w ∂P| ∂P) atTop (𝓝 0) := by
  intro H
  let G := clippedLogPartitionAverage hd β X
  have hH (n : ℕ) : Integrable (H n) P := by
    by_cases hn : 0 < n
    · exact (hlog n hn).div_const n
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst n
      simpa only [H, Nat.cast_zero, div_zero] using
        (integrable_const (0 : ℝ) : Integrable (fun _ : Ω => (0 : ℝ)) P)
  have hG (n : ℕ) : Integrable (G n) P := integrable_clippedLogPartitionAverage hd β hm n
  have hApprox := tendsto_integral_abs_log_partition_average_clipping hd β ν a ha he P X hm hl hlog
  have hEq := ae_eventually_log_partition_average_eq_clipped hd β ν a ha he P X hl
  have hAe := ae_tendsto_centered_clippedLogPartitionAverage hd β hβ ν P X hm hi hl
  have hMean := tendsto_integral_abs_centered_clippedLogPartitionAverage hd β hβ ν P X hm hi hl
  exact centered_convergence_of_approximation P H G hH hG hApprox hEq hAe hMean

end
end LeanPractice.PathOverlap.Internal
