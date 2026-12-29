module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseTimePairSum
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseWalkPairSum
public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt

import Drafts.PathOverlap.Frozen.CoarsePairSumBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal

/-- The step stored at index j takes the walk from physical time j to j+1. -/
private theorem walk_displacement_step {d N : ℕ} (hd : 0 < d) (s : WalkSteps d N)
    (j : ℕ) (hj : j < N) (k : Fin d) :
    walkPositionAt hd s (j + 1) hj k =
      walkPositionAt hd s j hj.le k +
        if (s ⟨j, hj⟩).1 = k then (if (s ⟨j, hj⟩).2 then (1 : ℤ) else -1) else 0 := by
  rw [← sub_eq_iff_eq_add']
  unfold walkPositionAt
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨j, hj⟩ : Fin N)]
  · simp only [Nat.lt_succ_self, true_and, lt_self_iff_false, false_and, ite_false, sub_zero]
  · intro r _ hr
    have hne : r.val ≠ j := fun he => hr (Fin.ext he)
    have he : r.val < j + 1 ↔ r.val < j := by omega
    simp only [he, sub_self]
  · intro he
    exact (he (Finset.mem_univ _)).elim

/-- Pair each path with the path that reverses the sign of step j.
The past stays fixed and the two cross terms cancel. -/
private theorem walk_displacement_succ {d N : ℕ} (hd : 0 < d)
    (i j : ℕ) (hij : i ≤ j) (hj : j < N) :
    (∑ s : WalkSteps d N, ∑ k : Fin d, ((walkPositionAt hd s i (hij.trans hj.le) k : ℝ) -
        (walkPositionAt hd s (j + 1) hj k : ℝ)) ^ 2) =
      (∑ s : WalkSteps d N, ∑ k : Fin d, ((walkPositionAt hd s i (hij.trans hj.le) k : ℝ) -
        (walkPositionAt hd s j hj.le k : ℝ)) ^ 2) + (2 * (d : ℝ)) ^ N := by
  let t : Fin N := ⟨j, hj⟩
  let flip : WalkSteps d N → WalkSteps d N :=
    fun s r => if r = t then ((s r).1, !(s r).2) else s r
  have hinv : Function.Involutive flip := by
    intro s
    funext r
    by_cases h : r = t <;> simp [flip, h]
  have hpast (s : WalkSteps d N) (u : ℕ) (hu : u ≤ j) (k : Fin d) :
      walkPositionAt hd (flip s) u (hu.trans hj.le) k =
        walkPositionAt hd s u (hu.trans hj.le) k := by
    unfold walkPositionAt
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : r = t
    · subst r
      simp only [t, not_lt.mpr hu, false_and, ite_false]
    · simp only [flip, ite_eq_right h]
  let F (u : ℕ) (hu : u ≤ N) (s : WalkSteps d N) :=
    ∑ k : Fin d, ((walkPositionAt hd s i (hij.trans hj.le) k : ℝ) -
      (walkPositionAt hd s u hu k : ℝ)) ^ 2
  have hpoint (s : WalkSteps d N) :
      F (j + 1) hj s + F (j + 1) hj (flip s) = 2 * F j hj.le s + 2 := by
    have htwo : (2 : ℝ) = ∑ k : Fin d, if (s t).1 = k then (2 : ℝ) else 0 := by
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    dsimp only [F]
    conv_rhs => rhs; rw [htwo]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [walk_displacement_step hd s j hj k, walk_displacement_step hd (flip s) j hj k,
      hpast s i hij k, hpast s j le_rfl k]
    have hflip : flip s ⟨j, hj⟩ = ((s t).1, !(s t).2) := ite_eq_left rfl
    rw [hflip]
    by_cases h : (s t).1 = k <;> cases (s t).2 <;>
      simp [Int.cast_add, show (⟨j, hj⟩ : Fin N) = t from rfl, h] <;> ring
  have hpair := Finset.sum_congr (s₁ := Finset.univ) rfl (fun s _ => hpoint s)
  have hswap : ∑ s, F (j + 1) hj (flip s) = ∑ s, F (j + 1) hj s :=
    Equiv.sum_comp (hinv.toPerm flip) _
  have hcard : (Fintype.card (WalkSteps d N) : ℝ) = (2 * (d : ℝ)) ^ N := by
    simp only [WalkSteps, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  rw [Finset.sum_add_distrib, hswap, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hpair
  change (∑ s, F (j + 1) hj s) = (∑ s, F j hj.le s) + (2 * (d : ℝ)) ^ N
  linarith only [hpair]

/-- The finite path sum of squared Euclidean displacements is the path count
times the lag. This also holds for exchanged or coincident observation times. -/
private theorem walk_displacement_sum {d N : ℕ} (hd : 0 < d) (x : LatticeSite d)
    (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) :
    (∑ s : WalkSteps d N, ∑ k : Fin d, (((x + walkPositionAt hd s i hi) k : ℝ) -
      ((x + walkPositionAt hd s j hj) k : ℝ)) ^ 2) =
        (2 * (d : ℝ)) ^ N * (Nat.dist i j : ℝ) := by
  have hle (a b : ℕ) (ha : a ≤ N) (hab : a ≤ b) (hb : b ≤ N) :
      (∑ s : WalkSteps d N, ∑ k : Fin d, ((walkPositionAt hd s a ha k : ℝ) -
        (walkPositionAt hd s b hb k : ℝ)) ^ 2) =
          (2 * (d : ℝ)) ^ N * ((b - a : ℕ) : ℝ) := by
    induction b, hab using Nat.le_induction with
    | base =>
      simp only [sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
        Nat.sub_self, Nat.cast_zero, mul_zero]
    | succ b hab ih =>
      rw [walk_displacement_succ hd a b hab hb, ih (by omega), Nat.succ_sub hab,
        Nat.cast_succ, mul_add, mul_one]
  simp only [Pi.add_apply, Int.cast_add, add_sub_add_left_eq_sub]
  rcases le_total i j with hij | hji
  · rw [Nat.dist_eq_sub_of_le hij]
    exact hle i j hi hij hj
  · rw [Nat.dist_eq_sub_of_le_right hji]
    refine Eq.trans ?_ (hle j i hj hji hi)
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
    exact sub_sq_comm _ _


/-- A missed pair costs at most δ times its squared displacement divided by
the time lag. Sum this inequality over all walks before summing over pairs. -/
private theorem retained_weight_bound {α : Type} [Fintype α] {d : ℕ}
    (Y : α → Fin d → ℝ) (δ C h w : ℝ)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hscale : 1 ≤ δ * C ^ 2)
    (hh : 0 < h) (hw : 0 ≤ w)
    (hm : (∑ s : α, ∑ k : Fin d, (Y s k) ^ 2) = (Fintype.card α : ℝ) * h) :
    (1 - δ) * w * (Fintype.card α : ℝ) ≤
      ∑ s : α, if ∀ k : Fin d, |Y s k| ≤ C * Real.sqrt h then w else 0 := by
  let R := fun s => if ∀ k : Fin d, |Y s k| ≤ C * Real.sqrt h then w else 0
  have point (s : α) : h * w ≤ h * R s + (w * δ) * ∑ k : Fin d, (Y s k) ^ 2 := by
    dsimp only [R]
    split_ifs with good
    · exact le_add_of_nonneg_right (by positivity)
    push Not at good
    obtain ⟨k, hk⟩ := good
    have bound : C ^ 2 * h ≤ ∑ j : Fin d, (Y s j) ^ 2 := by
      calc
        _ = (C * Real.sqrt h) ^ 2 := by rw [mul_pow, Real.sq_sqrt hh.le]
        _ ≤ |Y s k| ^ 2 := pow_le_pow_left₀ (by positivity) hk.le 2
        _ = (Y s k) ^ 2 := sq_abs _
        _ ≤ _ := Finset.single_le_sum (f := fun j => (Y s j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    rw [mul_zero, zero_add]
    calc
      _ ≤ (δ * C ^ 2) * (h * w) := le_mul_of_one_le_left (by positivity) hscale
      _ = (w * δ) * (C ^ 2 * h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (by positivity)
  have aux := Finset.sum_le_sum (s := Finset.univ) (fun s _ => point s)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hm] at aux
  change _ ≤ ∑ s, R s
  apply le_of_mul_le_mul_left _ hh
  linarith only [aux]

/-- The complement of the strict event includes equality at D/2. -/
private theorem half_weight_probability {α : Type} [Fintype α]
    (X : α → ℝ) (D δ : ℝ) (hp : 0 < D) (hX : ∀ s, X s ≤ D)
    (hmean : (1 - δ) * D * (Fintype.card α : ℝ) ≤ ∑ s, X s) :
    (1 - 2 * δ) * (Fintype.card α : ℝ) ≤
      ∑ s, if D / 2 < X s then (1 : ℝ) else 0 := by
  have point (s : α) :
      2 * X s ≤ D + D * (if D / 2 < X s then (1 : ℝ) else 0) := by
    split_ifs with h
    · linarith only [hX s]
    · linarith only [h]
  have aux := Finset.sum_le_sum (s := Finset.univ) (fun s _ => point s)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at aux
  apply le_of_mul_le_mul_left _ hp
  linarith only [hmean, aux]

public section

theorem coarse_walk_pair_sum_probability : (
∀ (δ : ℝ) (_hδ : 0 < δ),
  ∃ C : ℝ, ∃ hC : 1 ≤ C,
    ∀ (C₇ : ℝ) (h₇ : C ≤ C₇) (d : ℕ) (hd : 0 < d)
        (n : ℕ+) (hn : 1 < n.val) (x : LatticeSite d),
      let D := coarseTimePairSum n hn
      let X := fun s : WalkSteps d n.val =>
        coarseWalkPairSum n hn C₇ (zero_le_one.trans (hC.trans h₇))
          (fun i => x + walkPositionAt hd s i.val.val (Finset.mem_Icc.mp i.property).2)
      (1 - δ) * D ≤ (∑ s : WalkSteps d n.val, X s) / (2 * (d : ℝ)) ^ n.val ∧
      1 - 2 * δ ≤
        (∑ s : WalkSteps d n.val, if D / 2 < X s then (1 : ℝ) else 0) /
          (2 * (d : ℝ)) ^ n.val
) := by
  intro δ hδ
  refine ⟨max 1 (Real.sqrt (1 / δ)), le_max_left _ _, ?_⟩
  intro C₇ h₇ d hd n hn x D X
  have hC : 0 ≤ C₇ := zero_le_one.trans ((le_max_left _ _).trans h₇)
  have hscale : 1 ≤ δ * C₇ ^ 2 := by
    have hc := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans h₇) 2
    rw [Real.sq_sqrt (by positivity)] at hc
    exact (div_le_iff₀' hδ).mp hc
  have hcard : (Fintype.card (WalkSteps d n.val) : ℝ) = (2 * (d : ℝ)) ^ n.val := by
    simp only [WalkSteps, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  have hmean : (1 - δ) * D * (Fintype.card (WalkSteps d n.val) : ℝ) ≤ ∑ s, X s := by
    dsimp only [D, X, coarseTimePairSum, coarseWalkPairSum]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_comm (s := Finset.univ (α := WalkSteps d n.val))]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_comm (s := Finset.univ (α := WalkSteps d n.val))]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    simp only [ite_eq_right hij]
    have hne : i.val.val ≠ j.val.val := fun he => hij (Subtype.ext (Subtype.ext he))
    have hdist : 0 < (Nat.dist i.val.val j.val.val : ℝ) :=
      Nat.cast_pos.mpr (Nat.dist_pos_of_ne hne)
    refine retained_weight_bound (fun s k =>
      (((x + walkPositionAt hd s i.val.val (Finset.mem_Icc.mp i.property).2) k : ℝ) -
        ((x + walkPositionAt hd s j.val.val (Finset.mem_Icc.mp j.property).2) k : ℝ)))
      δ C₇ _ _ hδ hC hscale hdist (by positivity) ?_
    exact (walk_displacement_sum (N := n.val) hd x i.val.val j.val.val
      (Finset.mem_Icc.mp i.property).2 (Finset.mem_Icc.mp j.property).2).trans
      (congrArg (fun z : ℝ => z * (Nat.dist i.val.val j.val.val : ℝ)) hcard.symm)
  have hb := coarse_pair_sum_bounds n hn
  have hX (s : WalkSteps d n.val) : X s ≤ D :=
    (hb.2.2 d C₇ hC (fun i =>
      x + walkPositionAt hd s i.val.val (Finset.mem_Icc.mp i.property).2)).2
  have hcount : 0 < (2 * (d : ℝ)) ^ n.val := by positivity
  constructor
  · exact (le_div_iff₀ hcount).mpr (by rw [← hcard]; exact hmean)
  · exact (le_div_iff₀ hcount).mpr (by
      rw [← hcard]
      exact half_weight_probability X D δ hb.1 hX hmean)

end
end LeanPractice.PathOverlap.Internal
