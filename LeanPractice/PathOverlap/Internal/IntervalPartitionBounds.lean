module

public import LeanPractice.PathOverlap.Internal.IntervalDisorderBasics
public import LeanPractice.PathOverlap.Internal.PathConcatenation
public import LeanPractice.PathOverlap.Internal.FiniteDisorderBox
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Deterministic Markov decompositions of an interval perturbation. Physical
times remain 1 through N, including intervals meeting either endpoint. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
@[expose] public section

/-- Multiplying the disorder by this deterministic coefficient represents the
same finite perturbed Hamiltonian at coefficient one. -/
noncomputable def intervalCoefficientField {d : ℕ} (β : ℝ≥0) (t : ℝ) (a b : ℕ)
    (ω : ℕ+ × LatticeSite d → ℝ) (j : ℕ+ × LatticeSite d) : ℝ :=
  ((β : ℝ) + if a ≤ j.1.val ∧ j.1.val ≤ b then t else 0) * ω j

theorem polymerPathWeight_eq_of_scaled_fields {d N : ℕ} (hd : 0 < d)
    (β γ : ℝ≥0) (ω ζ : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N)
    (h : ∀ j, j.1.val ≤ N → (β : ℝ) * ω j = (γ : ℝ) * ζ j) :
    polymerPathWeight hd β ω s = polymerPathWeight hd γ ζ s := by
  unfold polymerPathWeight
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact h _ (Finset.mem_Icc.mp k.property).2

theorem partitionFunction_eq_of_scaled_fields {d N : ℕ} (hd : 0 < d)
    (β γ : ℝ≥0) (ω ζ : ℕ+ × LatticeSite d → ℝ)
    (h : ∀ j, j.1.val ≤ N → (β : ℝ) * ω j = (γ : ℝ) * ζ j) :
    partitionFunction hd β ω N = partitionFunction hd γ ζ N := by
  unfold partitionFunction
  apply congrArg (fun v : ℝ => v / (2 * (d : ℝ)) ^ N)
  exact Finset.sum_congr rfl fun s _ => polymerPathWeight_eq_of_scaled_fields hd β γ ω ζ s h

theorem sum_intervalCoefficientField {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (t : ℝ) (a b : ℕ) (ha : 1 ≤ a) (_hab : a ≤ b) (hb : b ≤ N)
    (ω : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) :
    (∑ k : ↥(Finset.Icc (1 : ℕ) N), intervalCoefficientField β t a b ω
      ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
        walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)) =
      (β : ℝ) * ∑ k : ↥(Finset.Icc (1 : ℕ) N), ω
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2) +
      t * ∑ k : ↥(Finset.Icc a b), ω
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (ha.trans (Finset.mem_Icc.mp k.property).1)⟩ : ℕ+),
          walkPositionAt hd s k.val ((Finset.mem_Icc.mp k.property).2.trans hb)) := by
  let F (k : ↥(Finset.Icc (1 : ℕ) N)) := ω
    ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
      walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)
  let e : ↥(Finset.Icc a b) → ↥(Finset.Icc (1 : ℕ) N) := fun k =>
    ⟨k.val, Finset.mem_Icc.mpr
      ⟨ha.trans (Finset.mem_Icc.mp k.property).1, (Finset.mem_Icc.mp k.property).2.trans hb⟩⟩
  have he : Function.Injective e := by
    intro k l hkl
    exact Subtype.ext (congrArg (fun z : ↥(Finset.Icc (1 : ℕ) N) => z.val) hkl)
  have hsum : (∑ k : ↥(Finset.Icc a b), F (e k)) =
      ∑ k : ↥(Finset.Icc (1 : ℕ) N), if a ≤ k.val ∧ k.val ≤ b then F k else 0 := by
    apply Fintype.sum_of_injective e he
    · intro k hk
      have hn : ¬ (a ≤ k.val ∧ k.val ≤ b) := by
        intro hp
        apply hk
        refine ⟨⟨k.val, Finset.mem_Icc.mpr hp⟩, ?_⟩
        exact Subtype.ext rfl
      exact ite_eq_right hn
    · intro k
      exact (ite_eq_left (Finset.mem_Icc.mp k.property)).symm
  have hpert : (∑ k : ↥(Finset.Icc (1 : ℕ) N),
      (if a ≤ k.val ∧ k.val ≤ b then t else 0) * F k) =
      t * ∑ k : ↥(Finset.Icc a b), F (e k) := by
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  change (∑ k : ↥(Finset.Icc (1 : ℕ) N),
    ((β : ℝ) + if a ≤ k.val ∧ k.val ≤ b then t else 0) * F k) = _
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpert]

theorem intervalPerturbedPartitionFunction_eq_coefficientField {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (t : ℝ) :
    intervalPerturbedPartitionFunction hd β ω a b ha hab hb t =
      partitionFunction hd 1 (intervalCoefficientField β t a b ω) N := by
  unfold intervalPerturbedPartitionFunction partitionFunction polymerPathWeight
  apply congrArg (fun v : ℝ => v / (2 * (d : ℝ)) ^ N)
  apply Finset.sum_congr rfl
  intro s _
  simp only [NNReal.coe_one, one_mul]
  exact congrArg Real.exp (sum_intervalCoefficientField hd β t a b ha hab hb ω s).symm

theorem partitionFunction_coefficientField_prefix {d r : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (t : ℝ) (a b : ℕ) (hr : r < a)
    (ω : ℕ+ × LatticeSite d → ℝ) :
    partitionFunction hd 1 (intervalCoefficientField β t a b ω) r = partitionFunction hd β ω r := by
  apply partitionFunction_eq_of_scaled_fields
  intro j hj
  have hn : ¬ (a ≤ j.1.val ∧ j.1.val ≤ b) := by omega
  simp only [intervalCoefficientField, ite_eq_right hn, add_zero, NNReal.coe_one, one_mul]

theorem partitionFunction_coefficientField_middle {d r m : ℕ} (hd : 0 < d)
    (β γ : ℝ≥0) (t : ℝ) (a b : ℕ) (hr : r + 1 = a) (hm : r + m = b)
    (hγ : (γ : ℝ) = (β : ℝ) + t) (ω : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d) :
    partitionFunction hd 1 ((intervalCoefficientField β t a b ω) ∘ shiftIndex r x) m =
      partitionFunction hd γ (ω ∘ shiftIndex r x) m := by
  apply partitionFunction_eq_of_scaled_fields
  intro j hj
  have hp : a ≤ (shiftIndex r x j).1.val ∧ (shiftIndex r x j).1.val ≤ b := by
    change a ≤ r + j.1.val ∧ r + j.1.val ≤ b
    constructor
    · exact hr.symm.trans_le (Nat.add_le_add_left j.1.property r)
    · exact (Nat.add_le_add_left hj r).trans_eq hm
  simp only [NNReal.coe_one, one_mul, Function.comp_apply, intervalCoefficientField,
    ite_eq_left hp, hγ]

theorem partitionFunction_coefficientField_suffix {d n : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (t : ℝ) (a b : ℕ) (ω : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d) :
    partitionFunction hd 1 ((intervalCoefficientField β t a b ω) ∘ shiftIndex b x) n =
      partitionFunction hd β (ω ∘ shiftIndex b x) n := by
  apply partitionFunction_eq_of_scaled_fields
  intro j _
  have hn : ¬ (a ≤ (shiftIndex b x j).1.val ∧ (shiftIndex b x j).1.val ≤ b) := by
    change ¬ (a ≤ b + j.1.val ∧ b + j.1.val ≤ b)
    intro hp
    exact (not_lt_of_ge hp.2) (lt_add_of_pos_right b j.1.property)
  simp only [NNReal.coe_one, one_mul, Function.comp_apply, intervalCoefficientField,
    ite_eq_right hn, add_zero]

theorem latticeBox_mono {d M N : ℕ} (hMN : M ≤ N) : latticeBox d M ⊆ latticeBox d N := by
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  have hcast : (M : ℤ) ≤ (N : ℤ) := by exact_mod_cast hMN
  exact Finset.mem_Icc.mpr ⟨(neg_le_neg hcast).trans hi.1, hi.2.trans hcast⟩

/-- One Markov split turns a uniform segment logarithm bound into the same
bound for the corresponding logarithm of a partition ratio. -/
theorem abs_log_partitionFunction_future_sub_le_center {d M n K : ℕ}
    (hd : 0 < d) (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ) (hM : M ≤ K)
    (m E : ℝ) (hbound : ∀ x ∈ latticeBox d K,
      |Real.log (partitionFunction hd β (ω ∘ shiftIndex M x) n) - m| ≤ E) :
    |Real.log (partitionFunction hd β ω (M + n)) -
      Real.log (partitionFunction hd β ω M) - m| ≤ E := by
  let : NeZero d := ⟨hd.ne'⟩
  let p (s : WalkSteps d M) := polymerPathProbability hd β ω M s
  let Z (s : WalkSteps d M) :=
    partitionFunction hd β (ω ∘ shiftIndex M (walkPositionAt hd s M le_rfl)) n
  have hp (s : WalkSteps d M) : 0 ≤ p s := (polymerPathProbability_pos hd β ω s).le
  have hs : ∑ s, p s = 1 := sum_polymerPathProbability hd β ω M
  have hZ (s : WalkSteps d M) : 0 < Z s := partitionFunction_pos hd β _ n
  have hzsum : 0 < ∑ s, p s * Z s := Finset.sum_pos
    (fun s _ => mul_pos (polymerPathProbability_pos hd β ω s) (hZ s)) Finset.univ_nonempty
  have hm := abs_log_weighted_sum_sub_le p Z hp hs hZ m E fun s =>
    hbound _ (latticeBox_mono hM (walkPositionAt_mem_latticeBox hd s M le_rfl))
  rw [partitionFunction_as_weighted_future,
    Real.log_mul (partitionFunction_pos hd β ω M).ne' hzsum.ne', add_sub_cancel_left]
  exact hm

/-- The common random prefix and deterministic suffix mean cancel in the four
log ratios. The hypotheses are ordinary conditional helper bounds, produced
by the separate uniform concentration construction. -/
theorem abs_interval_log_ratio_sub_means_le {d N : ℕ} (hd : 0 < d)
    (β γ : ℝ≥0) (t : ℝ) (hγ : (γ : ℝ) = (β : ℝ) + t)
    (ω : ℕ+ × LatticeSite d → ℝ) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (μb μg : ℕ → ℝ) (Eb Eg : ℝ)
    (hbb : ∀ v n : ℕ, v ≤ N → n ≤ N → ∀ x ∈ latticeBox d N,
      |Real.log (partitionFunction hd β (ω ∘ shiftIndex v x) n) - μb n| ≤ Eb)
    (hbg : ∀ v n : ℕ, v ≤ N → n ≤ N → ∀ x ∈ latticeBox d N,
      |Real.log (partitionFunction hd γ (ω ∘ shiftIndex v x) n) - μg n| ≤ Eg) :
    |Real.log (intervalPerturbedPartitionFunction hd β ω a b ha hab hb t /
      partitionFunction hd β ω N) -
        (μg (Finset.Icc a b).card - μb (Finset.Icc a b).card)| ≤ Eg + 3 * Eb := by
  let r := a - 1
  let m := b - r
  let q := N - b
  let η := intervalCoefficientField β t a b ω
  have hr : r + 1 = a := by dsimp only [r]; omega
  have hrlt : r < a := by omega
  have hm : r + m = b := by dsimp only [r, m]; omega
  have hq : b + q = N := by dsimp only [q]; omega
  have hrN : r ≤ N := by omega
  have hmN : m ≤ N := by omega
  have hqN : q ≤ N := by omega
  have hcard : (Finset.Icc a b).card = m := by rw [Nat.card_Icc]; dsimp only [m, r]; omega
  have hpre : partitionFunction hd 1 η r = partitionFunction hd β ω r :=
    partitionFunction_coefficientField_prefix hd β t a b hrlt ω
  have hmid := abs_log_partitionFunction_future_sub_le_center (M := r) (n := m) hd 1 η hrN
    (μg m) Eg fun x hx => by
      rw [partitionFunction_coefficientField_middle hd β γ t a b hr hm hγ ω x]
      exact hbg r m hrN hmN x hx
  rw [hm, hpre] at hmid
  have hsuf := abs_log_partitionFunction_future_sub_le_center (M := b) (n := q) hd 1 η hb
    (μb q) Eb fun x hx => by
      rw [partitionFunction_coefficientField_suffix hd β t a b ω x]
      exact hbb b q hb hqN x hx
  rw [hq] at hsuf
  have hmid0 := abs_log_partitionFunction_future_sub_le_center (M := r) (n := m) hd β ω hrN
    (μb m) Eb (hbb r m hrN hmN)
  rw [hm] at hmid0
  have hsuf0 := abs_log_partitionFunction_future_sub_le_center (M := b) (n := q) hd β ω hb
    (μb q) Eb (hbb b q hb hqN)
  rw [hq] at hsuf0
  have hp := intervalPerturbedPartitionFunction_eq_coefficientField hd β ω a b ha hab hb t
  rw [hp, Real.log_div (partitionFunction_pos hd 1 η N).ne'
    (partitionFunction_pos hd β ω N).ne', hcard]
  let A := Real.log (partitionFunction hd 1 η b) - Real.log (partitionFunction hd β ω r) - μg m
  let B := Real.log (partitionFunction hd 1 η N) - Real.log (partitionFunction hd 1 η b) - μb q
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
