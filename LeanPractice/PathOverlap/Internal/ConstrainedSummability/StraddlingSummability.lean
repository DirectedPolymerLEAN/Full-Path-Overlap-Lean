module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingMoments
public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.WindowEstimate
import LeanPractice.PathOverlap.Internal.ConstrainedSummability.WindowCriterion
import LeanPractice.PathOverlap.WalkPinningCoarseGraining

/-! The actual dimension-at-least-four case of constrained fractional-moment
summability. The recurrence constant is fixed before choosing a finite window;
the independently proved window estimate supplies that window. -/

open scoped BigOperators Classical
open Filter
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem constrained_fractional_moments_summable_four_plus {d : ℕ}
    (hd : 0 < d) (hd4 : 4 ≤ d) :
    Summable (fun n : ℕ+ =>
      (∑ s : WalkSteps d (n : ℕ),
        Real.rpow (walkPinningConstrainedPartitionFunction hd
          (Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹)) s) ((9 : ℝ) / 10)) /
            (2 * (d : ℝ)) ^ (n : ℕ)) := by
  have hd3 : 3 ≤ d := Nat.le_trans (Nat.le_succ 3) hd4
  have hγ0 : 0 < (9 / 10 : ℝ) := by norm_num
  have hγ1 : (9 / 10 : ℝ) < 1 := by norm_num
  obtain ⟨C, hC, hrec⟩ := constrained_fractional_moment_recurrence hd hd3
    (9 / 10 : ℝ) hγ0 hγ1
  let p : ℝ := (d : ℝ) * (9 / 10 : ℝ) / 2
  have hp : 1 < p := by
    have hdR : (4 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd4
    dsimp only [p]
    linarith only [hdR]
  let D : ℝ := C * (1 + (p - 1)⁻¹)
  have hD : 0 < D := mul_pos hC
    (add_pos zero_lt_one (inv_pos.mpr (sub_pos.mpr hp)))
  have hη : 0 < 1 / (2 * D) := div_pos zero_lt_one (mul_pos zero_lt_two hD)
  obtain ⟨L, hwindow⟩ := (finite_window_moment_sum_eventually_lt hd hd4
    (1 / (2 * D)) hη).exists
  let z : ℝ := 1 + (L : ℝ)⁻¹
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr L.pos
  have hz : 1 < z := lt_add_of_pos_right 1 (inv_pos.mpr hL)
  have hLge : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast L.pos
  have hinv : (L : ℝ)⁻¹ ≤ 1 := by
    simpa only [one_div] using (div_le_one hL).mpr hLge
  have hz2 : z ≤ 2 := by dsimp only [z]; linarith only [hinv]
  let a : ℕ → ℝ := fun M =>
    (∑ s : WalkSteps d M,
      Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) ((9 : ℝ) / 10)) /
        (2 * (d : ℝ)) ^ M
  have ha (M : ℕ) : 0 ≤ a M :=
    moment_average_nonneg hd hd3 (zero_le_one.trans hz.le) ((9 : ℝ) / 10)
  have hsmall : (∑ i ∈ Finset.range L.val,
      a i * Real.rpow ((L.val - i : ℕ) : ℝ) (1 - p)) < 1 / (2 * D) := hwindow
  have hcancel : D * (1 / (2 * D)) = (1 / 2 : ℝ) := by
    field_simp
  have hmass : C * (1 + (p - 1)⁻¹) *
      (∑ i ∈ Finset.range L.val,
        a i * Real.rpow ((L.val - i : ℕ) : ℝ) (1 - p)) < 1 := by
    change D * _ < 1
    exact ((mul_lt_mul_of_pos_left hsmall hD).trans_eq hcancel).trans (by norm_num)
  have hsNat : Summable a := summable_of_finite_window_recurrence a L p C hp hC.le ha hmass
    (fun N hN => hrec z hz hz2 L N hN)
  have hsPositive : Summable (fun n : ℕ+ => a (n : ℕ)) :=
    hsNat.comp_injective (fun _ _ h => Subtype.ext h)
  exact constrained_moments_summable_at_threshold_of_renewal hd hd3 hz hγ0 hsPositive

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
