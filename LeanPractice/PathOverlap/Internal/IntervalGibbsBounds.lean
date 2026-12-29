module

public import LeanPractice.PathOverlap.Internal.IntervalDisorderBasics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite Gibbs positive-excess bounds for both signs of an interval
observable, with finite disorder expectations under coordinate first moments. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem max_sub_le_abs_sub_of_le (x a c : ℝ) (hac : a ≤ c) :
    max (x - c) 0 ≤ |x - a| :=
  max_le ((sub_le_sub_left hac x).trans (le_abs_self _)) (abs_nonneg _)

theorem polymer_interval_upper_excess_le {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t : ℝ) (ht : 0 < t) (c : ℝ) :
    (∑ s : WalkSteps d N, polymerPathProbability hd β ω N s *
      max (pathIntervalDisorderAverage hd ω a b ha hab hb s - c) 0) ≤
      max ((Real.log (intervalPerturbedPartitionFunction hd β ω a b ha hab hb t /
        partitionFunction hd β ω N) / ((Finset.Icc a b).card : ℝ)) / t - c) 0 +
        Real.log 2 / (t * ((Finset.Icc a b).card : ℝ)) := by
  let p (s : WalkSteps d N) := polymerPathProbability hd β ω N s
  let H (s : WalkSteps d N) := pathIntervalDisorderAverage hd ω a b ha hab hb s
  let m : ℝ := (Finset.Icc a b).card
  have hh : 0 < t * m := mul_pos ht (interval_card_pos ha hab hb)
  have h := weighted_positive_excess_le p H (fun s => (polymerPathProbability_pos hd β ω s).le)
    (sum_polymerPathProbability hd β ω N) (t * m) hh c
  rw [polymer_interval_exp_moment_eq_partition_ratio hd β ω a b ha hab hb t] at h
  simpa only [p, H, m, div_div, mul_comm] using h

theorem polymer_interval_lower_excess_le {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t : ℝ) (ht : 0 < t) (c : ℝ) :
    (∑ s : WalkSteps d N, polymerPathProbability hd β ω N s *
      max (c - pathIntervalDisorderAverage hd ω a b ha hab hb s) 0) ≤
      max ((Real.log (intervalPerturbedPartitionFunction hd β ω a b ha hab hb (-t) /
        partitionFunction hd β ω N) / ((Finset.Icc a b).card : ℝ)) / t + c) 0 +
        Real.log 2 / (t * ((Finset.Icc a b).card : ℝ)) := by
  let p (s : WalkSteps d N) := polymerPathProbability hd β ω N s
  let H (s : WalkSteps d N) := pathIntervalDisorderAverage hd ω a b ha hab hb s
  let m : ℝ := (Finset.Icc a b).card
  have hh : 0 < t * m := mul_pos ht (interval_card_pos ha hab hb)
  have h := weighted_positive_excess_le p (fun s => -H s)
    (fun s => (polymerPathProbability_pos hd β ω s).le)
    (sum_polymerPathProbability hd β ω N) (t * m) hh (-c)
  have hmgf : (∑ s : WalkSteps d N, p s * Real.exp ((t * m) * (-H s))) =
      intervalPerturbedPartitionFunction hd β ω a b ha hab hb (-t) / partitionFunction hd β ω N := by
    convert polymer_interval_exp_moment_eq_partition_ratio hd β ω a b ha hab hb (-t) using 1
    apply Finset.sum_congr rfl
    intro s _
    congr 2
    ring
  rw [hmgf] at h
  have hc (v : ℝ) : -v - -c = c - v := by ring
  simpa only [hc, sub_neg_eq_add, p, H, m, div_div, mul_comm] using h

theorem integrable_polymer_interval_lower_excess {d N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (hd : 0 < d) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hX : ∀ j, Integrable (X j) P)
    (β : ℝ≥0) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (c : ℝ) :
    Integrable (fun z => ∑ s : WalkSteps d N,
      polymerPathProbability hd β (fun j => X j z) N s *
        max (c - pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s) 0) P := by
  apply integrable_finsetSum
  intro s _
  have hf := ((integrable_const c).sub
    (integrable_pathIntervalDisorderAverage hd P X hX a b ha hab hb s)).sup (integrable_const 0)
  have hp := (measurable_polymerPathProbability hd β (fun j => measurable_pi_apply j) s).comp_aemeasurable
    (aemeasurable_pi_iff.2 (fun j => (hX j).aemeasurable))
  refine hf.mono' (hp.mul hf.aemeasurable).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (polymerPathProbability_pos hd β _ s).le (le_max_right _ _))]
  exact mul_le_of_le_one_left (le_max_right _ _) (polymerPathProbability_le_one hd β _ s)

theorem integral_polymer_interval_upper_excess_le_ratio_error {d N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (hd : 0 < d) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hX : ∀ j, Integrable (X j) P)
    (β : ℝ≥0) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (t : ℝ) (ht : 0 < t) (c v : ℝ) (hvc : v / t ≤ c) :
    (∫ z, ∑ s : WalkSteps d N, polymerPathProbability hd β (fun j => X j z) N s *
      max (pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s - c) 0 ∂P) ≤
      (∫ z, |Real.log (intervalPerturbedPartitionFunction hd β (fun j => X j z) a b ha hab hb t /
        partitionFunction hd β (fun j => X j z) N) / ((Finset.Icc a b).card : ℝ) - v| ∂P) / t +
          Real.log 2 / (t * ((Finset.Icc a b).card : ℝ)) := by
  let m : ℝ := (Finset.Icc a b).card
  let R (z : Ω) := Real.log (intervalPerturbedPartitionFunction hd β (fun j => X j z) a b ha hab hb t /
    partitionFunction hd β (fun j => X j z) N) / m
  have hUi : Integrable (fun z => ∑ s : WalkSteps d N,
      polymerPathProbability hd β (fun j => X j z) N s *
        max (pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s - c) 0) P := by
    simpa only [sub_zero] using integrable_polymer_interval_upper_excess hd P X hX β a b ha hab hb c 0
  have hRi : Integrable (fun z => |R z - v|) P :=
    integrable_interval_log_ratio_error hd P X hX β a b ha hab hb t v
  have hBi : Integrable (fun z => |R z - v| / t + Real.log 2 / (t * m)) P :=
    (hRi.div_const t).add (integrable_const _)
  have hpoint (z : Ω) : (∑ s : WalkSteps d N, polymerPathProbability hd β (fun j => X j z) N s *
      max (pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s - c) 0) ≤
        |R z - v| / t + Real.log 2 / (t * m) := by
    have he : R z / t - v / t = (R z - v) / t := (sub_div _ _ _).symm
    calc
      _ ≤ max (R z / t - c) 0 + Real.log 2 / (t * m) :=
        polymer_interval_upper_excess_le hd β (fun j => X j z) a b ha hab hb t ht c
      _ ≤ |R z / t - v / t| + Real.log 2 / (t * m) :=
        add_le_add (max_sub_le_abs_sub_of_le _ _ _ hvc) le_rfl
      _ = _ := by rw [he, abs_div, abs_of_pos ht]
  calc
    _ ≤ ∫ z, |R z - v| / t + Real.log 2 / (t * m) ∂P := integral_mono hUi hBi hpoint
    _ = _ := by
      rw [integral_add (hRi.div_const t) (integrable_const _), integral_div,
        integral_const, probReal_univ, one_smul]

theorem integral_polymer_interval_lower_excess_le_ratio_error {d N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (hd : 0 < d) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hX : ∀ j, Integrable (X j) P)
    (β : ℝ≥0) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (t : ℝ) (ht : 0 < t) (c v : ℝ) (hvc : v / t ≤ -c) :
    (∫ z, ∑ s : WalkSteps d N, polymerPathProbability hd β (fun j => X j z) N s *
      max (c - pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s) 0 ∂P) ≤
      (∫ z, |Real.log (intervalPerturbedPartitionFunction hd β (fun j => X j z) a b ha hab hb (-t) /
        partitionFunction hd β (fun j => X j z) N) / ((Finset.Icc a b).card : ℝ) - v| ∂P) / t +
          Real.log 2 / (t * ((Finset.Icc a b).card : ℝ)) := by
  let m : ℝ := (Finset.Icc a b).card
  let R (z : Ω) := Real.log (intervalPerturbedPartitionFunction hd β (fun j => X j z) a b ha hab hb (-t) /
    partitionFunction hd β (fun j => X j z) N) / m
  have hUi := integrable_polymer_interval_lower_excess hd P X hX β a b ha hab hb c
  have hRi : Integrable (fun z => |R z - v|) P :=
    integrable_interval_log_ratio_error hd P X hX β a b ha hab hb (-t) v
  have hBi : Integrable (fun z => |R z - v| / t + Real.log 2 / (t * m)) P :=
    (hRi.div_const t).add (integrable_const _)
  have hpoint (z : Ω) : (∑ s : WalkSteps d N, polymerPathProbability hd β (fun j => X j z) N s *
      max (c - pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s) 0) ≤
        |R z - v| / t + Real.log 2 / (t * m) := by
    have he : R z / t - v / t = (R z - v) / t := (sub_div _ _ _).symm
    calc
      _ ≤ max (R z / t + c) 0 + Real.log 2 / (t * m) :=
        polymer_interval_lower_excess_le hd β (fun j => X j z) a b ha hab hb t ht c
      _ = max (R z / t - -c) 0 + Real.log 2 / (t * m) := by rw [sub_neg_eq_add]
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
