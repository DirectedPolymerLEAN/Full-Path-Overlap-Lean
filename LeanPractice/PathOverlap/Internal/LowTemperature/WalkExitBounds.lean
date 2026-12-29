module

public import LeanPractice.PathOverlap.Internal.LowTemperature.WalkPrefixMoments
import Mathlib.Tactic

/-! Elementary exponential and finite-union bounds for the existing finite walk.

All probabilities below are the literal uniform finite sums on `WalkSteps`.
Physical times run from one through the positive full horizon. The exponential
parameter is a real walk-moment parameter; no disorder or temperature is used.
The input is the independently certified finite-prefix coordinate moment bound.
The Chernoff step is written directly for finite sums, avoiding a new walk law.
-/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem real_abs_indicator_le_exp_pair (x R t : ℝ) (ht : 0 ≤ t) :
    (if R < |x| then (1 : ℝ) else 0) ≤
      Real.exp (-t * R) * (Real.exp (t * x) + Real.exp (-t * x)) := by
  split_ifs with h
  · rcases le_total 0 x with hx | hx
    · have hm : t * R ≤ t * x :=
        mul_le_mul_of_nonneg_left (by simpa only [abs_of_nonneg hx] using h.le) ht
      calc
        (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (-t * R + t * x) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-t * R) * Real.exp (t * x) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le
    · have hm : t * R ≤ t * (-x) :=
        mul_le_mul_of_nonneg_left (by simpa only [abs_of_nonpos hx] using h.le) ht
      calc
        (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (-t * R + -t * x) := Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (-t * R) * Real.exp (-t * x) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (Real.exp_pos _).le) (Real.exp_pos _).le
  · positivity

theorem finite_exists_indicator_le_sum {ι : Type*} [Fintype ι] (p : ι → Prop) :
    (if ∃ i, p i then (1 : ℝ) else 0) ≤ ∑ i, if p i then (1 : ℝ) else 0 := by
  classical
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    calc
      (1 : ℝ) = (if p i then (1 : ℝ) else 0) := (ite_eq_left hi).symm
      _ ≤ _ := Finset.single_le_sum (s := Finset.univ)
        (f := fun j : ι => if p j then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
  · exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)

theorem finite_walk_prefix_abs_tail_le {d : ℕ} (hd : 0 < d) (N : ℕ+)
    {m : ℕ} (hm : m ≤ N) (i : Fin d) (R : ℝ) (hR : 0 ≤ R) :
    (∑ s : WalkSteps d N,
      if R < |(walkPositionAt hd s m hm i : ℝ)| then (1 : ℝ) else 0) /
        (2 * (d : ℝ)) ^ (N : ℕ) ≤
      2 * Real.exp (-R ^ 2 / (2 * (N : ℝ))) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast N.property
  have hD : 0 < (2 * (d : ℝ)) ^ (N : ℕ) :=
    pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hd)) _
  let t : ℝ := R / (N : ℝ)
  have ht : 0 ≤ t := div_nonneg hR hN.le
  let X (s : WalkSteps d N) : ℝ := (walkPositionAt hd s m hm i : ℝ)
  have hs : (∑ s : WalkSteps d N, if R < |X s| then (1 : ℝ) else 0) ≤
      Real.exp (-t * R) * ((∑ s : WalkSteps d N, Real.exp (t * X s)) +
        ∑ s : WalkSteps d N, Real.exp (-t * X s)) := by
    calc
      _ ≤ ∑ s : WalkSteps d N,
          Real.exp (-t * R) * (Real.exp (t * X s) + Real.exp (-t * X s)) :=
        Finset.sum_le_sum (fun s _ => real_abs_indicator_le_exp_pair (X s) R t ht)
      _ = _ := by rw [← Finset.sum_add_distrib, Finset.mul_sum]
  have hmR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
  have hmgf (a : ℝ) :
      (∑ s : WalkSteps d N, Real.exp (a * X s)) / (2 * (d : ℝ)) ^ (N : ℕ) ≤
        Real.exp ((N : ℝ) * a ^ 2 / 2) :=
    (finite_walk_prefix_coordinate_mgf_le hd hm i a).trans <|
      Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmR (sq_nonneg a)) (by norm_num)
  have he : -t * R + (N : ℝ) * t ^ 2 / 2 = -R ^ 2 / (2 * (N : ℝ)) := by
    dsimp [t]
    field_simp
    ring
  calc
    _ ≤ (Real.exp (-t * R) * ((∑ s : WalkSteps d N, Real.exp (t * X s)) +
        ∑ s : WalkSteps d N, Real.exp (-t * X s))) / (2 * (d : ℝ)) ^ (N : ℕ) :=
      div_le_div_of_nonneg_right hs hD.le
    _ = Real.exp (-t * R) *
        ((∑ s : WalkSteps d N, Real.exp (t * X s)) / (2 * (d : ℝ)) ^ (N : ℕ) +
        (∑ s : WalkSteps d N, Real.exp (-t * X s)) / (2 * (d : ℝ)) ^ (N : ℕ)) := by
      rw [← add_div, mul_div_assoc]
    _ ≤ Real.exp (-t * R) *
        (Real.exp ((N : ℝ) * t ^ 2 / 2) + Real.exp ((N : ℝ) * (-t) ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hmgf t) (hmgf (-t))) (Real.exp_pos _).le
    _ = 2 * Real.exp (-R ^ 2 / (2 * (N : ℝ))) := by
      simp only [neg_sq]
      calc
        _ = 2 * (Real.exp (-t * R) * Real.exp ((N : ℝ) * t ^ 2 / 2)) := by ring
        _ = 2 * Real.exp (-t * R + (N : ℝ) * t ^ 2 / 2) := by rw [Real.exp_add]
        _ = _ := by rw [he]

theorem finite_walk_coordinate_exit_le {d : ℕ} (hd : 0 < d) (N : ℕ+)
    (i : Fin d) (R : ℝ) (hR : 0 ≤ R) :
    (∑ s : WalkSteps d N,
      if ∃ m : ↥(Finset.Icc (1 : ℕ) (N : ℕ)),
        R < |(walkPositionAt hd s m.val (Finset.mem_Icc.mp m.property).2 i : ℝ)|
      then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ (N : ℕ) ≤
      2 * (N : ℝ) * Real.exp (-R ^ 2 / (2 * (N : ℝ))) := by
  have hD : 0 ≤ (2 * (d : ℝ)) ^ (N : ℕ) := by positivity
  have hs : (∑ s : WalkSteps d N,
      if ∃ m : ↥(Finset.Icc (1 : ℕ) (N : ℕ)),
        R < |(walkPositionAt hd s m.val (Finset.mem_Icc.mp m.property).2 i : ℝ)|
      then (1 : ℝ) else 0) ≤
      ∑ s : WalkSteps d N, ∑ m : ↥(Finset.Icc (1 : ℕ) (N : ℕ)),
        if R < |(walkPositionAt hd s m.val (Finset.mem_Icc.mp m.property).2 i : ℝ)|
        then (1 : ℝ) else 0 :=
    Finset.sum_le_sum (fun s _ => finite_exists_indicator_le_sum _)
  calc
    _ ≤ (∑ s : WalkSteps d N, ∑ m : ↥(Finset.Icc (1 : ℕ) (N : ℕ)),
        if R < |(walkPositionAt hd s m.val (Finset.mem_Icc.mp m.property).2 i : ℝ)|
        then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ (N : ℕ) :=
      div_le_div_of_nonneg_right hs hD
    _ = ∑ m : ↥(Finset.Icc (1 : ℕ) (N : ℕ)),
        (∑ s : WalkSteps d N,
          if R < |(walkPositionAt hd s m.val (Finset.mem_Icc.mp m.property).2 i : ℝ)|
          then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ (N : ℕ) := by
      rw [Finset.sum_comm, Finset.sum_div]
    _ ≤ ∑ _m : ↥(Finset.Icc (1 : ℕ) (N : ℕ)),
        2 * Real.exp (-R ^ 2 / (2 * (N : ℝ))) :=
      Finset.sum_le_sum (fun m _ => finite_walk_prefix_abs_tail_le hd N
        (Finset.mem_Icc.mp m.property).2 i R hR)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring

end
end LeanPractice.PathOverlap.Internal.LowTemperature
