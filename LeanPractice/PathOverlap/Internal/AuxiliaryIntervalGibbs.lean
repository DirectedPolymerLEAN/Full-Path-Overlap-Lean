module

public import LeanPractice.PathOverlap.Internal.AuxiliaryIntervalFields
public import LeanPractice.PathOverlap.Internal.IntervalGibbsBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact exponential moments and positive excesses of h(omega), always under
original full-horizon polymer weights at the fixed physical temperature. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem polymer_auxiliary_interval_exp_moment_eq_partition_ratio {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t : ℝ) :
    (∑ s : WalkSteps d N, polymerPathProbability hd β ω N s *
      Real.exp ((t * ((Finset.Icc a b).card : ℝ)) *
        pathIntervalDisorderAverage hd (fun j => boundedDisorderObservable (ω j)) a b ha hab hb s)) =
      auxiliaryIntervalPartitionFunction hd β ω a b ha hab hb t / partitionFunction hd β ω N := by
  have hm : ((Finset.Icc a b).card : ℝ) ≠ 0 := (interval_card_pos ha hab hb).ne'
  let W := ∑ s : WalkSteps d N, polymerPathWeight hd β ω s
  let K := ∑ s : WalkSteps d N, polymerPathWeight hd β ω s *
    Real.exp ((t * ((Finset.Icc a b).card : ℝ)) *
      pathIntervalDisorderAverage hd (fun j => boundedDisorderObservable (ω j)) a b ha hab hb s)
  let D : ℝ := (2 * (d : ℝ)) ^ N
  have hW : W ≠ 0 := (sum_polymerPathWeight_pos hd β ω).ne'
  have hD : D ≠ 0 := by dsimp only [D]; positivity
  have hK : auxiliaryIntervalPartitionFunction hd β ω a b ha hab hb t = K / D := by
    unfold auxiliaryIntervalPartitionFunction
    apply congrArg (fun v : ℝ => v / D)
    apply Finset.sum_congr rfl
    intro s _
    change Real.exp _ = Real.exp _ * Real.exp _
    rw [← Real.exp_add]
    congr 1
    unfold pathIntervalDisorderAverage
    field_simp
  rw [hK]
  change (∑ s : WalkSteps d N, (polymerPathWeight hd β ω s / W) *
    Real.exp ((t * ((Finset.Icc a b).card : ℝ)) *
      pathIntervalDisorderAverage hd (fun j => boundedDisorderObservable (ω j)) a b ha hab hb s)) =
        (K / D) / (W / D)
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  change K / W = (K / D) / (W / D)
  field_simp

theorem polymer_auxiliary_interval_upper_excess_le {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t : ℝ) (ht : 0 < t) (c : ℝ) :
    (∑ s : WalkSteps d N, polymerPathProbability hd β ω N s *
      max (pathIntervalDisorderAverage hd (fun j => boundedDisorderObservable (ω j)) a b ha hab hb s - c) 0) ≤
      max ((Real.log (auxiliaryIntervalPartitionFunction hd β ω a b ha hab hb t /
        partitionFunction hd β ω N) / ((Finset.Icc a b).card : ℝ)) / t - c) 0 +
        Real.log 2 / (t * ((Finset.Icc a b).card : ℝ)) := by
  let p (s : WalkSteps d N) := polymerPathProbability hd β ω N s
  let H (s : WalkSteps d N) :=
    pathIntervalDisorderAverage hd (fun j => boundedDisorderObservable (ω j)) a b ha hab hb s
  let m : ℝ := (Finset.Icc a b).card
  have hh : 0 < t * m := mul_pos ht (interval_card_pos ha hab hb)
  have h := weighted_positive_excess_le p H (fun s => (polymerPathProbability_pos hd β ω s).le)
    (sum_polymerPathProbability hd β ω N) (t * m) hh c
  rw [polymer_auxiliary_interval_exp_moment_eq_partition_ratio hd β ω a b ha hab hb t] at h
  simpa only [p, H, m, div_div, mul_comm] using h

theorem integrable_polymer_auxiliary_interval_upper_excess {d N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (hd : 0 < d) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hX : ∀ j, AEMeasurable (X j) P)
    (β : ℝ≥0) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (r ε : ℝ) :
    Integrable (fun z => ∑ s : WalkSteps d N,
      polymerPathProbability hd β (fun j => X j z) N s *
      max (pathIntervalDisorderAverage hd (fun j => boundedDisorderObservable (X j z)) a b ha hab hb s
        - r - ε) 0) P := by
  have hH (j : ℕ+ × LatticeSite d) : Integrable (fun z => boundedDisorderObservable (X j z)) P := by
    have hmeas := continuous_boundedDisorderObservable.measurable.comp_aemeasurable (hX j)
    apply (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using abs_boundedDisorderObservable_le_one (X j z)
  apply integrable_finsetSum
  intro s _
  have hAvg := integrable_pathIntervalDisorderAverage hd P
    (fun j z => boundedDisorderObservable (X j z)) hH a b ha hab hb s
  have hf := (((hAvg.sub (integrable_const r)).sub (integrable_const ε)).sup (integrable_const 0))
  have hp := (measurable_polymerPathProbability hd β (fun j => measurable_pi_apply j) s).comp_aemeasurable
    (aemeasurable_pi_iff.2 hX)
  refine hf.mono' (hp.mul hf.aemeasurable).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (polymerPathProbability_pos hd β _ s).le (le_max_right _ _))]
  exact mul_le_of_le_one_left (le_max_right _ _) (polymerPathProbability_le_one hd β _ s)

theorem integral_polymer_auxiliary_interval_upper_excess_le_ratio_error {d N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hν : Integrable id ν)
    (hl : ∀ j, IdentDistrib (X j) id P ν)
    (β : ℝ≥0) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (t : ℝ) (ht : 0 < t) (c v : ℝ) (hvc : v / t ≤ c) :
    (∫ z, ∑ s : WalkSteps d N, polymerPathProbability hd β (fun j => X j z) N s *
      max (pathIntervalDisorderAverage hd (fun j => boundedDisorderObservable (X j z)) a b ha hab hb s - c) 0 ∂P) ≤
      (∫ z, |Real.log (auxiliaryIntervalPartitionFunction hd β (fun j => X j z) a b ha hab hb t /
        partitionFunction hd β (fun j => X j z) N) / ((Finset.Icc a b).card : ℝ) - v| ∂P) / t +
          Real.log 2 / (t * ((Finset.Icc a b).card : ℝ)) := by
  let m : ℝ := (Finset.Icc a b).card
  let R (z : Ω) := Real.log (auxiliaryIntervalPartitionFunction hd β (fun j => X j z) a b ha hab hb t /
    partitionFunction hd β (fun j => X j z) N) / m
  have hUi : Integrable (fun z => ∑ s : WalkSteps d N,
      polymerPathProbability hd β (fun j => X j z) N s *
      max (pathIntervalDisorderAverage hd (fun j => boundedDisorderObservable (X j z)) a b ha hab hb s - c) 0) P := by
    simpa only [sub_zero] using integrable_polymer_auxiliary_interval_upper_excess hd P X
      (fun j => (hl j).aemeasurable_fst) β a b ha hab hb c 0
  have hRi : Integrable (fun z => |R z - v|) P :=
    integrable_auxiliary_interval_log_ratio_error hd ν P X hν hl β a b ha hab hb t v
  have hBi : Integrable (fun z => |R z - v| / t + Real.log 2 / (t * m)) P :=
    (hRi.div_const t).add (integrable_const _)
  have hpoint (z : Ω) : (∑ s : WalkSteps d N, polymerPathProbability hd β (fun j => X j z) N s *
      max (pathIntervalDisorderAverage hd (fun j => boundedDisorderObservable (X j z)) a b ha hab hb s - c) 0) ≤
        |R z - v| / t + Real.log 2 / (t * m) := by
    have he : R z / t - v / t = (R z - v) / t := (sub_div _ _ _).symm
    calc
      _ ≤ max (R z / t - c) 0 + Real.log 2 / (t * m) :=
        polymer_auxiliary_interval_upper_excess_le hd β (fun j => X j z) a b ha hab hb t ht c
      _ ≤ |R z / t - v / t| + Real.log 2 / (t * m) :=
        add_le_add (max_sub_le_abs_sub_of_le _ _ _ hvc) le_rfl
      _ = _ := by rw [he, abs_div, abs_of_pos ht]
  calc
    _ ≤ ∫ z, |R z - v| / t + Real.log 2 / (t * m) ∂P := integral_mono hUi hBi hpoint
    _ = _ := by
      rw [integral_add (hRi.div_const t) (integrable_const _), integral_div,
        integral_const, probReal_univ, one_smul]

end
end LeanPractice.PathOverlap.Internal
