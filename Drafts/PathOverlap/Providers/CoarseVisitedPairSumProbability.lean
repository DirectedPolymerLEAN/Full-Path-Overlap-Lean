module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseVisitedBlockSites
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarsePairCoefficient
public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt

import Drafts.PathOverlap.Frozen.WalkMaximalDisplacement
import Drafts.PathOverlap.Frozen.CoarseWalkPairSumProbability
import Drafts.PathOverlap.Frozen.CoarseVisitedPairSum
import Drafts.PathOverlap.Frozen.CoarsePairSumBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal

private theorem stay_of_no_crossing {d : ℕ} (hd : 0 < d) (n : ℕ+) (C₆ : ℝ)
    (a x : LatticeSite d)
    (hx : ∀ j : Fin d, |(x j : ℝ) - (a j : ℝ)| ≤ Real.sqrt (n.val : ℝ))
    (s : WalkSteps d n.val)
    (h : ¬ ∃ (i : ℕ) (hi : i ≤ n.val) (j : Fin d),
      (C₆ - 1) * Real.sqrt (n.val : ℝ) ≤ |(walkPositionAt hd s i hi j : ℝ)|) :
    ∀ i : ↥(Finset.Icc (1 : ℕ+) n), ∀ j : Fin d,
      |(x + walkPositionAt hd s i.val.val (Finset.mem_Icc.mp i.property).2) j - a j| ≤
        (⌊C₆ * Real.sqrt (n.val : ℝ)⌋₊ : ℤ) := by
  intro i j
  have hi : i.val.val ≤ n.val := (Finset.mem_Icc.mp i.property).2
  let y := walkPositionAt hd s i.val.val hi j
  have hy : |(y : ℝ)| < (C₆ - 1) * Real.sqrt (n.val : ℝ) :=
    lt_of_not_ge fun hge => h ⟨i.val.val, hi, j, hge⟩
  change |x j + y - a j| ≤ (⌊C₆ * Real.sqrt (n.val : ℝ)⌋₊ : ℤ)
  rw [← Int.natCast_natAbs]
  apply Nat.cast_le.mpr
  apply Nat.le_floor
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_add, add_sub_right_comm]
  refine (abs_add_le ..).trans ((add_le_add (hx j) hy.le).trans ?_)
  rw [sub_mul, one_mul, add_comm, sub_add_cancel]

public section

theorem coarse_visited_pair_sum_probability : (
∀ (δ : ℝ) (_hδ : 0 < δ),
  ∃ A : ℝ, ∃ hA : 1 ≤ A, ∃ B : ℝ, ∃ hB : 1 ≤ B,
    ∀ (C₆ C₇ : ℝ) (h₆ : A ≤ C₆) (h₇ : B ≤ C₇)
        (d : ℕ) (hd : 0 < d) (n k : ℕ+) (hn : 1 < n.val) (a x : LatticeSite d)
        (_hx : ∀ j : Fin d, |(x j : ℝ) - (a j : ℝ)| ≤ Real.sqrt (n.val : ℝ)),
      let r := ⌊C₆ * Real.sqrt (n.val : ℝ)⌋₊
      let V := fun p q : ↥(coarseSpaceTimeBlock n k a r) =>
        coarsePairCoefficient n hn C₆ C₇ (zero_lt_one.trans_le (hA.trans h₆))
          (zero_lt_one.trans_le (hB.trans h₇)) p.val q.val
      let S := fun (s : WalkSteps d n.val) (i : ↥(Finset.Icc (1 : ℕ+) n)) =>
        x + walkPositionAt hd s i.val.val (Finset.mem_Icc.mp i.property).2
      let T := fun s => coarseVisitedBlockSites n k a r (S s)
      1 - δ ≤
        (∑ s : WalkSteps d n.val,
          if (∀ i : ↥(Finset.Icc (1 : ℕ+) n), ∀ j : Fin d, |S s i j - a j| ≤ (r : ℤ)) ∧
              Real.sqrt (Real.log (n.val : ℝ)) / (200 * C₆ * C₇) <
                ∑ p ∈ T s, ∑ q ∈ T s, V p q
          then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ n.val
) := by
  intro δ hδ
  obtain ⟨B, hB, hpair⟩ := coarse_walk_pair_sum_probability (δ / 4) (by positivity)
  have hA : 1 ≤ 1 + Real.sqrt (2 / δ) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  refine ⟨_, hA, B, hB, ?_⟩
  intro C₆ C₇ h₆ h₇ d hd n k hn a x hx r V S T
  have hC₆ : 0 < C₆ := zero_lt_one.trans_le (hA.trans h₆)
  have hC₇ : 0 < C₇ := zero_lt_one.trans_le (hB.trans h₇)
  have hn' : 0 < (n.val : ℝ) := by exact_mod_cast n.pos
  have hcut : Real.sqrt (2 / δ) ≤ C₆ - 1 := by linarith only [h₆]
  have hpos : 0 < C₆ - 1 := lt_of_lt_of_le (by positivity) hcut
  let R := (C₆ - 1) * Real.sqrt (n.val : ℝ)
  have hR : 0 < R := mul_pos hpos (Real.sqrt_pos.2 hn')
  have hscale : (n.val : ℝ) / R ^ 2 ≤ δ / 2 := by
    have hsq : 2 / δ ≤ (C₆ - 1) ^ 2 := by
      simpa only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 / δ by positivity)] using
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hcut 2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    unfold R
    rw [mul_pow, Real.sq_sqrt hn'.le]
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hsq) hn'.le]
  have hout := (walk_maximal_displacement_le d hd n R hR).trans hscale
  have hX := (hpair C₇ h₇ d hd n hn x).2
  let D := coarseTimePairSum n hn
  let X := fun s : WalkSteps d n.val => coarseWalkPairSum n hn C₇ hC₇.le (S s)
  let crosses := fun s : WalkSteps d n.val => ∃ (i : ℕ) (hi : i ≤ n.val) (j : Fin d),
    R ≤ |(walkPositionAt hd s i hi j : ℝ)|
  have hgood (s : WalkSteps d n.val) (h : D / 2 < X s) (hc : ¬ crosses s) :
      (∀ i : ↥(Finset.Icc (1 : ℕ+) n), ∀ j : Fin d, |S s i j - a j| ≤ (r : ℤ)) ∧
        Real.sqrt (Real.log (n.val : ℝ)) / (200 * C₆ * C₇) <
          ∑ p ∈ T s, ∑ q ∈ T s, V p q := by
    have hs := stay_of_no_crossing hd n C₆ a x hx s hc
    refine ⟨hs, ?_⟩
    have heq : (∑ p ∈ T s, ∑ q ∈ T s, V p q) = X s / (100 * C₆ * C₇) :=
      (coarse_visited_pair_sum d n k a r (S s)).2 hn C₆ C₇ hC₆ hC₇ hs
    rw [heq]
    have hlt := lt_of_le_of_lt (div_le_div_of_nonneg_right
      (coarse_pair_sum_bounds n hn).2.1 (show (0 : ℝ) ≤ 2 by norm_num)) h
    convert div_lt_div_of_pos_right hlt (show 0 < 100 * C₆ * C₇ by positivity) using 1
    ring
  -- Remove the crossing paths from the paths having enough pair weight.
  calc
    1 - δ ≤ (∑ s, if D / 2 < X s then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ n.val -
        (∑ s, if crosses s then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ n.val := by
      exact le_trans (by linarith only [] : 1 - δ ≤ 1 - 2 * (δ / 4) - δ / 2)
        (sub_le_sub hX hout)
    _ ≤ _ := by
      rw [← sub_div, ← Finset.sum_sub_distrib]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => ?_) (by positivity)
      by_cases h : D / 2 < X s
      · rw [ite_eq_left h]
        by_cases hc : crosses s
        · rw [ite_eq_left hc, sub_self]
          split <;> norm_num
        · rw [ite_eq_right hc, sub_zero, ite_eq_left (hgood s h hc)]
      · rw [ite_eq_right h]
        split <;> split <;> norm_num

end
end LeanPractice.PathOverlap.Internal
