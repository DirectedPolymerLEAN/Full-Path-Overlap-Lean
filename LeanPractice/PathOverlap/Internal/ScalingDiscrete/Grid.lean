module

public import LeanPractice.PathOverlap.Internal.ScalingWeak.Meet
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Data.PNat.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

public import Mathlib.Analysis.SpecificLimits.Basic

/-! The time grid for Remark 1.4 uses manuscript times 1 through N. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal
namespace LeanPractice.PathOverlap.Internal.ScalingDiscrete

noncomputable section
@[expose] public section

def unitTime : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc 0 1), ⟨by simp [Real.volume_Icc]⟩⟩

def rightEndpoint (N : ℕ+) (t : ℝ) : ℝ :=
  (⌈t * (N.val : ℝ)⌉₊ : ℝ) / (N.val : ℝ)

lemma measurable_rightEndpoint (N : ℕ+) : Measurable (rightEndpoint N) :=
  ((measurable_of_countable (fun i : ℕ => (i : ℝ))).comp
    (measurable_id.mul_const (N.val : ℝ)).nat_ceil).div_const _

def grid (N : ℕ+) : ProbabilityMeasure ℝ :=
  unitTime.map (rightEndpoint N)

lemma size_pos (N : ℕ+) : (0 : ℝ) < N.val := by exact_mod_cast N.property

lemma subsequence {n : ℕ → ℕ+} (hn : StrictMono n) : Tendsto n atTop atTop := by
  have h : StrictMono (fun i => (n i).val) := fun _ _ h => hn h
  exact tendsto_atTop.2 fun b => h.tendsto_atTop.eventually (eventually_ge_atTop b.val)

lemma tendsto_grid {n : ℕ → ℕ+} (hn : StrictMono n) :
    Tendsto (fun j => grid (n j)) atTop (𝓝 unitTime) := by
  have h : StrictMono (fun i => (n i).val) := fun _ _ h => hn h
  have hN : Tendsto (fun i => ((n i).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.tendsto_atTop
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [grid, ProbabilityMeasure.toMeasure_map, integral_map
    (measurable_rightEndpoint _).aemeasurable f.continuous.aestronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · exact fun i => (f.continuous.measurable.comp
      (measurable_rightEndpoint (n i))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _
  · change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    suffices hlim : Tendsto (fun j => rightEndpoint (n j) t) atTop (𝓝 t) from
      (f.continuous.tendsto t).comp hlim
    have hu : Tendsto (fun i => t + (((n i).val : ℝ))⁻¹) atTop (𝓝 t) := by
      simpa only [add_zero, Pi.inv_apply] using (tendsto_const_nhds (x := t)).add hN.inv_tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
    · exact fun j => (le_div_iff₀ (size_pos _)).2 (Nat.le_ceil _)
    · intro j
      change rightEndpoint (n j) t ≤ t + ((n j).val : ℝ)⁻¹
      rw [rightEndpoint, div_le_iff₀ (size_pos _), add_mul, inv_mul_cancel₀ (size_pos _).ne']
      exact (Nat.ceil_lt_add_one (mul_nonneg ht.1 (size_pos _).le)).le

/-- Every arrival time has at least the mass of its half-open cell. -/
lemma mass_grid (N : ℕ+) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N.val) :
    ENNReal.ofReal (1 / (N.val : ℝ)) ≤
      (grid N : Measure ℝ) {(k : ℝ) / (N.val : ℝ)} := by
  have hp := size_pos N
  have cell : Ioc (((k - 1 : ℕ) : ℝ) / N.val) ((k : ℝ) / N.val) ⊆ Icc (0 : ℝ) 1 :=
    fun t ht => ⟨(div_nonneg (Nat.cast_nonneg _) hp.le).trans ht.1.le, ht.2.trans
      ((div_le_one hp).2 (by exact_mod_cast hk.2))⟩
  rw [grid, ProbabilityMeasure.map_apply' _ (measurable_rightEndpoint _).aemeasurable
    (measurableSet_singleton _)]
  refine le_trans (b := (unitTime : Measure ℝ)
    (Ioc (((k - 1 : ℕ) : ℝ) / N.val) ((k : ℝ) / N.val))) ?_ (measure_mono ?_)
  · change _ ≤ (volume.restrict (Icc (0 : ℝ) 1)) _
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 cell, Real.volume_Ioc,
      ← sub_div, Nat.cast_sub hk.1, Nat.cast_one, sub_sub_cancel]
  · intro t ht
    have he := (Nat.ceil_eq_iff (show k ≠ 0 from Nat.ne_of_gt hk.1)).2
      (And.intro ((div_lt_iff₀ hp).1 ht.1) ((le_div_iff₀ hp).1 ht.2))
    exact show rightEndpoint N t = _ by rw [rightEndpoint, he]

end
end

end LeanPractice.PathOverlap.Internal.ScalingDiscrete
