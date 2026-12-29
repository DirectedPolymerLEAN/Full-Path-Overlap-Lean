module

public import LeanPractice.PathOverlap.Internal.AuxiliaryIntervalFields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three-segment comparison for the bounded observable perturbation.
Only the middle segment has its site energy changed. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem partitionFunction_auxiliaryIntervalField_prefix {d r : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (t : ℝ) (a b : ℕ) (hr : r < a) (ω : ℕ+ × LatticeSite d → ℝ) :
    partitionFunction hd 1 (auxiliaryIntervalField β t a b ω) r = partitionFunction hd β ω r := by
  apply partitionFunction_eq_of_scaled_fields
  intro j hj
  have hn : ¬ (a ≤ j.1.val ∧ j.1.val ≤ b) := by omega
  simp only [auxiliaryIntervalField, ite_eq_right hn, zero_mul, add_zero, NNReal.coe_one, one_mul]

theorem partitionFunction_auxiliaryIntervalField_middle {d r m : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (t : ℝ) (a b : ℕ) (hr : r + 1 = a) (hm : r + m = b)
    (ω : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d) :
    partitionFunction hd 1 ((auxiliaryIntervalField β t a b ω) ∘ shiftIndex r x) m =
      auxiliaryPartitionFunction hd β (ω ∘ shiftIndex r x) m t := by
  unfold auxiliaryPartitionFunction
  apply partitionFunction_eq_of_scaled_fields
  intro j hj
  have hp : a ≤ (shiftIndex r x j).1.val ∧ (shiftIndex r x j).1.val ≤ b := by
    change a ≤ r + j.1.val ∧ r + j.1.val ≤ b
    constructor
    · exact hr.symm.trans_le (Nat.add_le_add_left j.1.property r)
    · exact (Nat.add_le_add_left hj r).trans_eq hm
  simp only [NNReal.coe_one, one_mul, Function.comp_apply, auxiliaryIntervalField, ite_eq_left hp]

theorem partitionFunction_auxiliaryIntervalField_suffix {d n : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (t : ℝ) (a b : ℕ) (ω : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d) :
    partitionFunction hd 1 ((auxiliaryIntervalField β t a b ω) ∘ shiftIndex b x) n =
      partitionFunction hd β (ω ∘ shiftIndex b x) n := by
  apply partitionFunction_eq_of_scaled_fields
  intro j _
  have hn : ¬ (a ≤ (shiftIndex b x j).1.val ∧ (shiftIndex b x j).1.val ≤ b) := by
    change ¬ (a ≤ b + j.1.val ∧ b + j.1.val ≤ b)
    intro hp
    exact (not_lt_of_ge hp.2) (lt_add_of_pos_right b j.1.property)
  simp only [NNReal.coe_one, one_mul, Function.comp_apply, auxiliaryIntervalField,
    ite_eq_right hn, zero_mul, add_zero]

theorem abs_auxiliary_interval_log_ratio_sub_means_le {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (t : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (μb μg : ℕ → ℝ) (Eb Eg : ℝ)
    (hbb : ∀ v n : ℕ, v ≤ N → n ≤ N → ∀ x ∈ latticeBox d N,
      |Real.log (partitionFunction hd β (ω ∘ shiftIndex v x) n) - μb n| ≤ Eb)
    (hbg : ∀ v n : ℕ, v ≤ N → n ≤ N → ∀ x ∈ latticeBox d N,
      |Real.log (auxiliaryPartitionFunction hd β (ω ∘ shiftIndex v x) n t) - μg n| ≤ Eg) :
    |Real.log (auxiliaryIntervalPartitionFunction hd β ω a b ha hab hb t /
      partitionFunction hd β ω N) -
        (μg (Finset.Icc a b).card - μb (Finset.Icc a b).card)| ≤ Eg + 3 * Eb := by
  let r := a - 1
  let m := b - r
  let q := N - b
  let ζ := auxiliaryIntervalField β t a b ω
  have hr : r + 1 = a := by dsimp only [r]; omega
  have hrlt : r < a := by omega
  have hm : r + m = b := by dsimp only [r, m]; omega
  have hq : b + q = N := by dsimp only [q]; omega
  have hrN : r ≤ N := by omega
  have hmN : m ≤ N := by omega
  have hqN : q ≤ N := by omega
  have hcard : (Finset.Icc a b).card = m := by rw [Nat.card_Icc]; dsimp only [m, r]; omega
  have hpre : partitionFunction hd 1 ζ r = partitionFunction hd β ω r :=
    partitionFunction_auxiliaryIntervalField_prefix hd β t a b hrlt ω
  have hmid := abs_log_partitionFunction_future_sub_le_center (M := r) (n := m) hd 1 ζ hrN
    (μg m) Eg fun x hx => by
      rw [partitionFunction_auxiliaryIntervalField_middle hd β t a b hr hm ω x]
      exact hbg r m hrN hmN x hx
  rw [hm, hpre] at hmid
  have hsuf := abs_log_partitionFunction_future_sub_le_center (M := b) (n := q) hd 1 ζ hb
    (μb q) Eb fun x hx => by
      rw [partitionFunction_auxiliaryIntervalField_suffix hd β t a b ω x]
      exact hbb b q hb hqN x hx
  rw [hq] at hsuf
  have hmid0 := abs_log_partitionFunction_future_sub_le_center (M := r) (n := m) hd β ω hrN
    (μb m) Eb (hbb r m hrN hmN)
  rw [hm] at hmid0
  have hsuf0 := abs_log_partitionFunction_future_sub_le_center (M := b) (n := q) hd β ω hb
    (μb q) Eb (hbb b q hb hqN)
  rw [hq] at hsuf0
  have hp := auxiliaryIntervalPartitionFunction_eq_field hd β ω a b ha hab hb t
  rw [hp, Real.log_div (partitionFunction_pos hd 1 ζ N).ne'
    (partitionFunction_pos hd β ω N).ne', hcard]
  let A := Real.log (partitionFunction hd 1 ζ b) - Real.log (partitionFunction hd β ω r) - μg m
  let B := Real.log (partitionFunction hd 1 ζ N) - Real.log (partitionFunction hd 1 ζ b) - μb q
  let C := Real.log (partitionFunction hd β ω b) - Real.log (partitionFunction hd β ω r) - μb m
  let D := Real.log (partitionFunction hd β ω N) - Real.log (partitionFunction hd β ω b) - μb q
  calc
    _ = |(A + B) - (C + D)| := by congr 1; dsimp only [A, B, C, D]; ring
    _ ≤ |A + B| + |C + D| := abs_sub _ _
    _ ≤ (|A| + |B|) + (|C| + |D|) := add_le_add (abs_add_le A B) (abs_add_le C D)
    _ ≤ (Eg + Eb) + (Eb + Eb) := add_le_add (add_le_add hmid hsuf) (add_le_add hmid0 hsuf0)
    _ = _ := by ring

end
end LeanPractice.PathOverlap.Internal
