module

public import LeanPractice.PathOverlap.Internal.CountableWeightedSumLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite normalized approximations that retain one fixed positive weight. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology ENNReal

universe u v

namespace LeanPractice.PathOverlap.Internal

public section

theorem tendsto_finset_insert {ι : Type v} (i₀ : ι) :
    Tendsto (fun F : Finset ι => insert i₀ F) atTop atTop := by
  refine tendsto_atTop.2 fun S => ?_
  filter_upwards [eventually_ge_atTop S] with F hF
  exact hF.trans (Finset.subset_insert i₀ F)

theorem normalized_finset_weighted_sum_bounds {ι : Type v}
    (π Y : ι → ℝ) (hπ : ∀ i, 0 ≤ π i) (hπsum : HasSum π (1 : ℝ))
    (Z : ℝ) (hYsum : HasSum (fun i => π i * Y i) Z)
    (hYpos : ∀ i, 0 < Y i) (i₀ : ι) (hi₀ : 0 < π i₀) (F : Finset ι) :
    let G := insert i₀ F
    let s := ∑ i ∈ G, π i
    let A := ∑ i ∈ G, π i * Y i
    0 < s ∧ s ≤ 1 ∧ 0 < A ∧
      π i₀ * Y i₀ ≤ A / s ∧ A / s ≤ Z / π i₀ := by
  let G := insert i₀ F
  let s := ∑ i ∈ G, π i
  let A := ∑ i ∈ G, π i * Y i
  have hn (i : ι) : 0 ≤ π i * Y i := mul_nonneg (hπ i) (hYpos i).le
  have hmass : π i₀ ≤ s := Finset.single_le_sum (fun i _ => hπ i) (Finset.mem_insert_self _ _)
  have hspos : 0 < s := hi₀.trans_le hmass
  have hsle : s ≤ 1 :=
    (hπsum.summable.sum_le_tsum G (fun i _ => hπ i)).trans_eq hπsum.tsum_eq
  have hsite : π i₀ * Y i₀ ≤ A :=
    Finset.single_le_sum (fun i _ => hn i) (Finset.mem_insert_self _ _)
  have hApos : 0 < A := (mul_pos hi₀ (hYpos i₀)).trans_le hsite
  have hAZ : A ≤ Z :=
    (hYsum.summable.sum_le_tsum G (fun i _ => hn i)).trans_eq hYsum.tsum_eq
  refine ⟨hspos, hsle, hApos, ?_, ?_⟩
  · apply (le_div_iff₀ hspos).2
    calc
      (π i₀ * Y i₀) * s ≤ (π i₀ * Y i₀) * 1 :=
        mul_le_mul_of_nonneg_left hsle (hn i₀)
      _ = π i₀ * Y i₀ := mul_one _
      _ ≤ A := hsite
  · exact (div_le_div_of_nonneg_right hAZ hspos.le).trans
      (div_le_div_of_nonneg_left (hApos.trans_le hAZ).le hi₀ hmass)

theorem finite_normalized_log_integral_tendsto {ι : Type v} [Countable ι]
    (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i) (hs : HasSum π (1 : ℝ))
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ι → Ω → ℝ) (hYint : ∀ i, Integrable (Y i) P)
    (Z : Ω → ℝ) (hZint : Integrable Z P)
    (hAE : ∀ᵐ z ∂P, HasSum (fun i => π i * Y i z) (Z z) ∧
      0 < Z z ∧ ∀ i, 0 < Y i z)
    (i₀ : ι) (hi₀ : 0 < π i₀)
    (hlog : Integrable (fun z => Real.log (Y i₀ z)) P) :
    Tendsto (fun F : Finset ι => ∫ z,
      Real.log ((∑ i ∈ insert i₀ F, π i * Y i z) /
        (∑ i ∈ insert i₀ F, π i)) ∂P)
      atTop (𝓝 (∫ z, Real.log (Z z) ∂P)) := by
  let bound : Ω → ℝ := fun z => Z z / π i₀ + |Real.log (π i₀)| + |Real.log (Y i₀ z)|
  have hbound : Integrable bound P :=
    ((hZint.div_const (π i₀)).add (integrable_const |Real.log (π i₀)|)).add hlog.abs
  apply tendsto_integral_filter_of_dominated_convergence bound
  · exact Eventually.of_forall fun F =>
      (Real.measurable_log.comp_aemeasurable
        ((integrable_finsetSum (insert i₀ F) (fun i _ => (hYint i).const_mul (π i))).div_const
          (∑ i ∈ insert i₀ F, π i)).aemeasurable).aestronglyMeasurable
  · apply Eventually.of_forall
    intro F
    filter_upwards [hAE] with z hz
    obtain ⟨hmass, _, hraw, hlower, hupper⟩ :=
      normalized_finset_weighted_sum_bounds π (fun i => Y i z) hπ hs (Z z) hz.1 hz.2.2 i₀ hi₀ F
    have ha := div_pos hraw hmass
    calc
      ‖Real.log ((∑ i ∈ insert i₀ F, π i * Y i z) / (∑ i ∈ insert i₀ F, π i))‖
          ≤ (∑ i ∈ insert i₀ F, π i * Y i z) / (∑ i ∈ insert i₀ F, π i) +
              |Real.log (π i₀)| + |Real.log (Y i₀ z)| :=
        abs_log_le_of_pos_mul_le hi₀ (hz.2.2 i₀) ha hlower
      _ ≤ bound z := by
        change (∑ i ∈ insert i₀ F, π i * Y i z) / (∑ i ∈ insert i₀ F, π i) +
          |Real.log (π i₀)| + |Real.log (Y i₀ z)| ≤
          Z z / π i₀ + |Real.log (π i₀)| + |Real.log (Y i₀ z)|
        linarith only [hupper]
  · exact hbound
  · filter_upwards [hAE] with z hz
    have hraw : Tendsto (fun F : Finset ι => ∑ i ∈ insert i₀ F, π i * Y i z)
        atTop (𝓝 (Z z)) := hz.1.comp (tendsto_finset_insert i₀)
    have hmass : Tendsto (fun F : Finset ι => ∑ i ∈ insert i₀ F, π i)
        atTop (𝓝 (1 : ℝ)) := hs.comp (tendsto_finset_insert i₀)
    have hratio : Tendsto
        (fun F : Finset ι => (∑ i ∈ insert i₀ F, π i * Y i z) / (∑ i ∈ insert i₀ F, π i))
        atTop (𝓝 (Z z)) := by
      have hdiv : Tendsto
          (fun F : Finset ι => (∑ i ∈ insert i₀ F, π i * Y i z) / (∑ i ∈ insert i₀ F, π i))
          atTop (𝓝 (Z z / (1 : ℝ))) := hraw.div hmass one_ne_zero
      simpa only [div_one] using hdiv
    exact (Real.continuousAt_log hz.2.1.ne').tendsto.comp hratio

theorem finite_collision_sum_le_one {ι : Type v} (F : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hF : 0 < ∑ i ∈ F, a i) :
    0 ≤ (∑ i ∈ F, (a i / (∑ j ∈ F, a j)) ^ 2) ∧
      (∑ i ∈ F, (a i / (∑ j ∈ F, a j)) ^ 2) ≤ 1 := by
  have hn (i : ι) : 0 ≤ a i / (∑ j ∈ F, a j) := div_nonneg (ha i) hF.le
  have hle (i : ι) (hi : i ∈ F) : a i / (∑ j ∈ F, a j) ≤ 1 :=
    (div_le_one hF).2 (Finset.single_le_sum (fun j _ => ha j) hi)
  refine ⟨Finset.sum_nonneg fun i _ => sq_nonneg _, ?_⟩
  calc
    ∑ i ∈ F, (a i / (∑ j ∈ F, a j)) ^ 2 ≤ ∑ i ∈ F, a i / (∑ j ∈ F, a j) :=
      Finset.sum_le_sum fun i hi => by
        simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left (hle i hi) (hn i)
    _ = 1 := by rw [← Finset.sum_div, div_self hF.ne']

theorem finite_collision_sum_tendsto {ι : Type v} (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (Z : ℝ) (hs : HasSum a Z) (hZ : 0 < Z) (i₀ : ι) :
    Tendsto (fun F : Finset ι => ∑ i ∈ insert i₀ F,
      (a i / (∑ j ∈ insert i₀ F, a j)) ^ 2) atTop
      (𝓝 (∑' i, (a i / Z) ^ 2)) := by
  have hle (i : ι) : a i ≤ Z :=
    (hs.summable.le_tsum i (fun j _ => ha j)).trans_eq hs.tsum_eq
  have hsq : Summable (fun i => (a i) ^ 2) :=
    (hs.summable.mul_left Z).of_norm_bounded fun i => by
      rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
      exact mul_le_mul_of_nonneg_right (hle i) (ha i)
  have hnum : Tendsto (fun F : Finset ι => ∑ i ∈ insert i₀ F, (a i) ^ 2)
      atTop (𝓝 (∑' i, (a i) ^ 2)) := hsq.hasSum.comp (tendsto_finset_insert i₀)
  have hden : Tendsto (fun F : Finset ι => ∑ i ∈ insert i₀ F, a i)
      atTop (𝓝 Z) := hs.comp (tendsto_finset_insert i₀)
  have hratio : Tendsto
      (fun F : Finset ι => (∑ i ∈ insert i₀ F, (a i) ^ 2) / (∑ j ∈ insert i₀ F, a j) ^ 2)
      atTop (𝓝 ((∑' i, (a i) ^ 2) / Z ^ 2)) :=
    hnum.div (hden.pow 2) (pow_ne_zero 2 hZ.ne')
  simpa only [div_pow, Finset.sum_div, tsum_div_const] using hratio

theorem finite_collision_integral_tendsto {ι : Type v} [Countable ι]
    (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i) (hs : HasSum π (1 : ℝ))
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ι → Ω → ℝ) (hYint : ∀ i, Integrable (Y i) P)
    (Z : Ω → ℝ)
    (hAE : ∀ᵐ z ∂P, HasSum (fun i => π i * Y i z) (Z z) ∧
      0 < Z z ∧ ∀ i, 0 < Y i z)
    (i₀ : ι) (hi₀ : 0 < π i₀) :
    Tendsto (fun F : Finset ι => ∫ z, ∑ i ∈ insert i₀ F,
      (π i * Y i z / (∑ j ∈ insert i₀ F, π j * Y j z)) ^ 2 ∂P)
      atTop (𝓝 (∫ z, ∑' i, (π i * Y i z / Z z) ^ 2 ∂P)) := by
  apply tendsto_integral_filter_of_norm_le_const
  · apply Eventually.of_forall
    intro F
    have hden : AEMeasurable (fun z => ∑ j ∈ insert i₀ F, π j * Y j z) P :=
      (integrable_finsetSum (insert i₀ F) (fun j _ => (hYint j).const_mul (π j))).aemeasurable
    exact ((insert i₀ F).aemeasurable_fun_sum fun i _ =>
      (((hYint i).aemeasurable.const_mul (π i)).div hden).pow_const 2).aestronglyMeasurable
  · refine ⟨1, Eventually.of_forall fun F => ?_⟩
    filter_upwards [hAE] with z hz
    have hraw := (normalized_finset_weighted_sum_bounds π (fun i => Y i z)
      hπ hs (Z z) hz.1 hz.2.2 i₀ hi₀ F).2.2.1
    have hbounds := finite_collision_sum_le_one (insert i₀ F) (fun i => π i * Y i z)
      (fun i => mul_nonneg (hπ i) (hz.2.2 i).le) hraw
    rw [Real.norm_of_nonneg hbounds.1]
    exact hbounds.2
  · filter_upwards [hAE] with z hz
    exact finite_collision_sum_tendsto (fun i => π i * Y i z)
      (fun i => mul_nonneg (hπ i) (hz.2.2 i).le) (Z z) hz.1 hz.2.1 i₀

theorem sum_normalized_finset_weights {ι : Type v} (F : Finset ι) (π : ι → ℝ)
    (hs : 0 < ∑ i ∈ F, π i) :
    (∑ i : F, π i / (∑ j ∈ F, π j)) = 1 := by
  rw [Finset.sum_coe_sort F (fun i => π i / (∑ j ∈ F, π j)),
    ← Finset.sum_div, div_self hs.ne']

theorem normalized_weighted_finset_sum {ι : Type v} (F : Finset ι) (π Y : ι → ℝ) :
    (∑ i : F, (π i / (∑ j ∈ F, π j)) * Y i) =
      (∑ i ∈ F, π i * Y i) / (∑ j ∈ F, π j) := by
  rw [Finset.sum_coe_sort F (fun i => (π i / (∑ j ∈ F, π j)) * Y i)]
  simp_rw [div_mul_eq_mul_div]
  rw [Finset.sum_div]

theorem normalized_finset_collision {ι : Type v} (F : Finset ι) (π Y : ι → ℝ)
    (hs : 0 < ∑ i ∈ F, π i) (hY : 0 < ∑ i ∈ F, π i * Y i) :
    (∑ i : F, (((π i / (∑ j ∈ F, π j)) * Y i) /
      (∑ j : F, (π j / (∑ k ∈ F, π k)) * Y j)) ^ 2) =
    (∑ i ∈ F, (π i * Y i / (∑ j ∈ F, π j * Y j)) ^ 2) := by
  rw [normalized_weighted_finset_sum F π Y]
  rw [Finset.sum_coe_sort F (fun i =>
    (((π i / (∑ j ∈ F, π j)) * Y i) /
      ((∑ j ∈ F, π j * Y j) / (∑ j ∈ F, π j))) ^ 2)]
  apply Finset.sum_congr rfl
  intro i hi
  apply congrArg (fun t : ℝ => t ^ 2)
  field_simp [hs.ne', hY.ne']

end
end LeanPractice.PathOverlap.Internal
