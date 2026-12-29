module

public import LeanPractice.PathOverlap.Internal.LowTemperature.PathDensityIdentity
public import LeanPractice.PathOverlap.Internal.FinitePartitionMaxima
import LeanPractice.PathOverlap.Internal.CriticalPhase.ProductComparison
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Comparison of bounded functions of the normalized partition function

Every path visits each physical time-site at most once. Use the certified
density formula on these finite sets to compare expectations. Clipping at
one gives an integrable bound independent of the length of the path.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal.CriticalPhase
public section

variable {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hi : iIndepFun X P) (hl : ∀ j, IdentDistrib (X j) id P ν)

include hi hl in
theorem integral_min_one_partition_le (hm : ∀ j, Measurable (X j))
    {s t : ℝ≥0} (hst : s < t)
    (es : Integrable (fun x : ℝ => Real.exp ((s : ℝ) * x)) ν)
    (et : Integrable (fun x : ℝ => Real.exp ((t : ℝ) * x)) ν) (N : ℕ) :
    (∫ z, min 1 (normalizedPartitionFunction hd ν t et (fun i => X i z) N) ∂P) ≤
      ∫ z, min 1 (normalizedPartitionFunction hd ν s es (fun i => X i z) N) ∂P := by
  let T : WalkSteps d N → Finset (ℕ+ × LatticeSite d) := fun p => Finset.univ.image
    (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
      ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
        walkPositionAt hd p k.val (Finset.mem_Icc.mp k.property).2))
  have hD : 0 < (2 * (d : ℝ)) ^ N :=
    pow_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hd)) _
  simp only [LowTemperature.normalizedPartitionFunction_eq_average_path_density,
    finiteEnvironmentTiltDensity]
  exact integral_min_one_sum_prod_le ν P X hm hi hl T _ hD s.property hst es et

include hi hl in
theorem tendsto_integral_min_one_partition (β : ℝ≥0)
    (e : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (L : Ω → ℝ) (h : ∀ᵐ z ∂P, Tendsto
      (fun n => normalizedPartitionFunction hd ν β e (fun i => X i z) n)
      atTop (𝓝 (L z))) :
    Integrable (fun z => min 1 (L z)) P ∧
      Tendsto (fun n => ∫ z, min 1 (normalizedPartitionFunction hd ν β e
        (fun i => X i z) n) ∂P) atTop (𝓝 (∫ z, min 1 (L z) ∂P)) := by
  let F (n : ℕ) (z : Ω) := min 1 (normalizedPartitionFunction hd ν β e (fun i => X i z) n)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) P :=
    ((integrable_const (1 : ℝ)).inf
      (integrable_normalizedPartitionFunction hd ν β e P X hi hl n)).aestronglyMeasurable
  have hb (n : ℕ) (z : Ω) : ‖F n z‖ ≤ 1 := by
    have hn : 0 ≤ F n z :=
      le_min zero_le_one (normalizedPartitionFunction_pos hd ν β e _ _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact min_le_left _ _
  have ht : ∀ᵐ z ∂P, Tendsto (fun n => F n z) atTop (𝓝 (min 1 (L z))) := by
    filter_upwards [h] with z hz
    exact tendsto_const_nhds.min hz
  have h1 : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const _
  refine ⟨h1.mono' (aestronglyMeasurable_of_tendsto_ae _ hm ht) ?_,
    tendsto_integral_of_dominated_convergence _ hm h1 (fun n => Eventually.of_forall (hb n)) ht⟩
  filter_upwards [ht] with z hz
  exact le_of_tendsto' hz.norm fun n => hb n z

end
end LeanPractice.PathOverlap.Internal.CriticalPhase
