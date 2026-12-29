module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.ChangeEpsilon
public import Mathlib.Topology.Order.LiminfLimsup
import LeanPractice.PathOverlap.WalkPinningChangeWeight
import Drafts.PathOverlap.Frozen.WalkPinningQuadraticSecondMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal
public section

/-- The elementary finite second-moment tail estimate with its normalization explicit. -/
theorem finite_average_tail_le_second_moment {ι : Type*} [Fintype ι]
    (F : ι → ℝ) {D K C : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hC : (∑ i, (F i) ^ (2 : ℕ)) / D ≤ C) :
    (∑ i, if K < F i then (1 : ℝ) else 0) / D ≤ C / K ^ (2 : ℕ) := by
  have hK2 : 0 < K ^ (2 : ℕ) := pow_pos hK _
  have hsum : (∑ i, if K < F i then (1 : ℝ) else 0) ≤
      (∑ i, (F i) ^ (2 : ℕ)) / K ^ (2 : ℕ) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : K < F i
    · rw [ite_eq_left hi]
      exact (le_div_iff₀ hK2).mpr (by simpa only [one_mul] using pow_le_pow_left₀ hK.le hi.le 2)
    · rw [ite_eq_right hi]
      exact div_nonneg (sq_nonneg _) hK2.le
  calc
    _ ≤ ((∑ i, (F i) ^ (2 : ℕ)) / K ^ (2 : ℕ)) / D :=
      div_le_div_of_nonneg_right hsum hD.le
    _ = ((∑ i, (F i) ^ (2 : ℕ)) / D) / K ^ (2 : ℕ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hC hK2.le

/-- A nonnegative bounded family has a nonnegative real-valued limsup. -/
theorem nonneg_real_limsup {ι : Type*} (l : Filter ι) [Filter.NeBot l]
    (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) : 0 ≤ Filter.limsup f l := by
  apply Filter.le_limsup_of_le (Filter.isBoundedUnder_of ⟨1, h1⟩)
  intro b hb
  obtain ⟨i, hi⟩ := hb.exists
  exact (h0 i).trans hi

/-- A bound uniform in the inner variable can be passed through its limsup. -/
theorem iterated_limsup_zero_of_uniform_bound {ι : Type*} (l : Filter ι) [Filter.NeBot l]
    (f : ℝ → ι → ℝ) (b : ℝ → ℝ) (h0 : ∀ K i, 0 ≤ f K i)
    (h1 : ∀ K i, f K i ≤ 1) (hb : ∀ K, 0 < K → ∀ i, f K i ≤ b K)
    (ht : Filter.Tendsto b Filter.atTop (𝓝 (0 : ℝ))) :
    Filter.Tendsto (fun K : ℝ => Filter.limsup (f K) l) Filter.atTop (𝓝 (0 : ℝ)) := by
  refine squeeze_zero' (Filter.Eventually.of_forall (fun K => nonneg_real_limsup l (f K) (h0 K) (h1 K))) ?_ ht
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with K hK
  exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le l (h0 K))
    (Filter.Eventually.of_forall (hb K hK))

/-- Both limits follow from the actual, independently certified moment bound. -/
theorem walk_pinning_block_quadratic_iterated_tail_limits :
    ∀ (d : ℕ) (hd : 0 < d) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1),
      Filter.Tendsto
        (fun K : ℝ => Filter.limsup
          (fun L : ℕ+ => walkPinningChangeEpsilon hd L K γ hγ hγ1) Filter.atTop)
        Filter.atTop (𝓝 (0 : ℝ)) ∧
      Filter.Tendsto
        (fun K : ℝ => Filter.limsup
          (fun L : ℕ+ =>
            (∑ s : WalkSteps d (L : ℕ),
              if K < walkPinningBlockQuadraticForm hd L s 1 (by simp) then (1 : ℝ) else 0) /
              (2 * (d : ℝ)) ^ (L : ℕ)) Filter.atTop)
        Filter.atTop (𝓝 (0 : ℝ)) := by
  intro d hd γ hγ hγ1
  obtain ⟨C, _hC, hbound⟩ := LeanPractice.PathOverlap.uniform_walk_pinning_block_quadratic_second_moment d hd
  let q (K : ℝ) (L : ℕ+) : ℝ :=
    (∑ s : WalkSteps d (L : ℕ),
      if K < walkPinningBlockQuadraticForm hd L s 1 (by simp) then (1 : ℝ) else 0) /
      (2 * (d : ℝ)) ^ (L : ℕ)
  have hq0 (K : ℝ) (L : ℕ+) : 0 ≤ q K L := average_walk_indicator_nonneg hd _
  have hq1 (K : ℝ) (L : ℕ+) : q K L ≤ 1 := average_walk_indicator_le_one hd _
  have hqbound (K : ℝ) (hK : 0 < K) (L : ℕ+) : q K L ≤ C / K ^ (2 : ℕ) :=
    finite_average_tail_le_second_moment (fun s => walkPinningBlockQuadraticForm hd L s 1 (by simp))
      (pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hd)) _) hK (hbound L)
  have hdecay : Filter.Tendsto (fun K : ℝ => C / K ^ (2 : ℕ)) Filter.atTop (𝓝 (0 : ℝ)) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds (Filter.tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  have ha : 0 < (1 - γ) / γ := div_pos (sub_pos.mpr hγ1) hγ
  constructor
  · apply iterated_limsup_zero_of_uniform_bound Filter.atTop
      (fun K L => walkPinningChangeEpsilon hd L K γ hγ hγ1)
      (fun K => (C / K ^ (2 : ℕ)) ^ ((1 - γ) / γ))
      (fun K L => walkPinningChangeEpsilon_nonneg hd L K γ hγ hγ1)
      (fun K L => walkPinningChangeEpsilon_le_one hd L K γ hγ hγ1)
    · intro K hK L
      exact Real.rpow_le_rpow (hq0 K L) (hqbound K hK L) ha.le
    · exact hdecay.rpow_const_nhds_zero ha
  · exact iterated_limsup_zero_of_uniform_bound Filter.atTop q (fun K => C / K ^ (2 : ℕ))
      hq0 hq1 hqbound hdecay

end
end LeanPractice.PathOverlap.Providers
