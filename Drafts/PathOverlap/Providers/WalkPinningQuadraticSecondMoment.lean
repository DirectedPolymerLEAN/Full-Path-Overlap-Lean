module

public import LeanPractice.PathOverlap.WalkPinningChangeWeight
public import Mathlib.NumberTheory.Harmonic.Defs
public import LeanPractice.PathOverlap.Internal.PathConcatenation
import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal
public section

theorem change_matrix_entry_sq {L : ℕ+}
    (i j : ↥(Finset.Icc (1 : ℕ) (L : ℕ))) :
    (walkPinningChangeMatrixEntry L i j) ^ (2 : ℕ) =
      if i = j then 0 else
        (((L : ℕ) : ℝ) * Real.log ((L : ℕ) : ℝ))⁻¹ *
          (|((j.val : ℕ) : ℝ) - ((i.val : ℕ) : ℝ)|)⁻¹ := by
  by_cases hij : i = j
  · subst j
    rw [walkPinningChangeMatrixEntry_diag]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), ite_true]
  · have hL : (1 : ℝ) ≤ (L : ℕ) := by exact_mod_cast L.property
    rw [walkPinningChangeMatrixEntry_of_ne L hij, ite_eq_right hij, mul_pow, inv_pow, inv_pow,
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL)),
      Real.sq_sqrt (abs_nonneg _)]

theorem harmonic_real_eq_sum (n : ℕ) :
    (harmonic n : ℝ) = ∑ r ∈ Finset.Icc (1 : ℕ) n, (r : ℝ)⁻¹ := by
  rw [harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

/-- An injective list of positive distances contributes at most the harmonic sum. -/
theorem sum_inverse_distances_le_harmonic {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (n : ℕ) (f : ι → ℕ) (hf : ∀ i ∈ U, f i ∈ Finset.Icc 1 n)
    (hinj : Set.InjOn f U) :
    (∑ i ∈ U, ((f i : ℕ) : ℝ)⁻¹) ≤ harmonic n := by
  rw [harmonic_real_eq_sum]
  have hsub : U.image f ⊆ Finset.Icc 1 n := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact hf i hi
  calc
    _ = ∑ r ∈ U.image f, (r : ℝ)⁻¹ := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun r _ _ => inv_nonneg.mpr (Nat.cast_nonneg r))

theorem off_diagonal_inverse_distance_split {L : ℕ+}
    (i j : ↥(Finset.Icc (1 : ℕ) (L : ℕ))) :
    (if i = j then 0 else (|((j.val : ℕ) : ℝ) - ((i.val : ℕ) : ℝ)|)⁻¹) =
      (if j.val < i.val then (((i.val - j.val : ℕ) : ℝ))⁻¹ else 0) +
      (if i.val < j.val then (((j.val - i.val : ℕ) : ℝ))⁻¹ else 0) := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true, lt_self_iff_false, ite_false, add_zero]
  · have hv : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · have hr : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hlt.le
      simp only [hij, hlt, not_lt.mpr hlt.le, ite_true, ite_false, zero_add]
      rw [Nat.cast_sub hlt.le, abs_of_nonneg (sub_nonneg.mpr hr)]
    · have hr : (j.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hgt.le
      simp only [hij, hgt, not_lt.mpr hgt.le, ite_true, ite_false, add_zero]
      rw [Nat.cast_sub hgt.le, abs_of_nonpos (sub_nonpos.mpr hr), neg_sub]

theorem off_diagonal_inverse_distance_row_le {L : ℕ+}
    (i : ↥(Finset.Icc (1 : ℕ) (L : ℕ))) :
    (∑ j : ↥(Finset.Icc (1 : ℕ) (L : ℕ)),
      if i = j then 0 else (|((j.val : ℕ) : ℝ) - ((i.val : ℕ) : ℝ)|)⁻¹) ≤
        2 * (harmonic (L : ℕ) : ℝ) := by
  let U : Finset ↥(Finset.Icc (1 : ℕ) (L : ℕ)) := Finset.univ.filter (fun j => j.val < i.val)
  let V : Finset ↥(Finset.Icc (1 : ℕ) (L : ℕ)) := Finset.univ.filter (fun j => i.val < j.val)
  have hU := sum_inverse_distances_le_harmonic U (L : ℕ) (fun j => i.val - j.val) (by
    intro j hj
    have hji := (Finset.mem_filter.mp hj).2
    have hi := Finset.mem_Icc.mp i.property
    exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hji, (Nat.sub_le _ _).trans hi.2⟩) (by
    intro a ha b hb he
    apply Subtype.ext
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    change i.val - a.val = i.val - b.val at he
    omega)
  have hV := sum_inverse_distances_le_harmonic V (L : ℕ) (fun j => j.val - i.val) (by
    intro j hj
    have hij := (Finset.mem_filter.mp hj).2
    have hj' := Finset.mem_Icc.mp j.property
    exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hij, (Nat.sub_le _ _).trans hj'.2⟩) (by
    intro a ha b hb he
    apply Subtype.ext
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    change a.val - i.val = b.val - i.val at he
    omega)
  simp only [U, Finset.sum_filter] at hU
  simp only [V, Finset.sum_filter] at hV
  simp_rw [off_diagonal_inverse_distance_split]
  rw [Finset.sum_add_distrib]
  linarith only [hU, hV]

theorem change_matrix_row_sq_le (L : ℕ+)
    (i : ↥(Finset.Icc (1 : ℕ) (L : ℕ))) :
    (∑ j : ↥(Finset.Icc (1 : ℕ) (L : ℕ)), (walkPinningChangeMatrixEntry L i j) ^ (2 : ℕ)) ≤
      (((L : ℕ) : ℝ) * Real.log ((L : ℕ) : ℝ))⁻¹ * (2 * (harmonic (L : ℕ) : ℝ)) := by
  have hL : (1 : ℝ) ≤ (L : ℕ) := by exact_mod_cast L.property
  have hc : 0 ≤ (((L : ℕ) : ℝ) * Real.log ((L : ℕ) : ℝ))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL))
  calc
    _ = (((L : ℕ) : ℝ) * Real.log ((L : ℕ) : ℝ))⁻¹ *
        ∑ j : ↥(Finset.Icc (1 : ℕ) (L : ℕ)),
          if i = j then 0 else (|((j.val : ℕ) : ℝ) - ((i.val : ℕ) : ℝ)|)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [change_matrix_entry_sq]
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left hij, mul_zero]
      · rw [ite_eq_right hij, ite_eq_right hij]
    _ ≤ _ := mul_le_mul_of_nonneg_left (off_diagonal_inverse_distance_row_le i) hc

/-- A uniform square-sum bound for the actual coefficient matrix, including length one. -/
theorem change_matrix_square_sum_uniform (L : ℕ+) :
    (∑ i : ↥(Finset.Icc (1 : ℕ) (L : ℕ)),
      ∑ j : ↥(Finset.Icc (1 : ℕ) (L : ℕ)), (walkPinningChangeMatrixEntry L i j) ^ (2 : ℕ)) ≤
        2 * (1 + (Real.log 2)⁻¹) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hL : L = 1
  · subst L
    have hz : (∑ i : ↥(Finset.Icc (1 : ℕ) (1 : ℕ+)),
        ∑ j : ↥(Finset.Icc (1 : ℕ) (1 : ℕ+)),
          (walkPinningChangeMatrixEntry 1 i j) ^ (2 : ℕ)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      rw [walkPinningChangeMatrixEntry_one i j]
      norm_num
    rw [hz]
    positivity
  · have hLn : (L : ℕ) ≠ 1 := fun he => hL (Subtype.ext he)
    have hLgt : 1 < (L : ℕ) := lt_of_le_of_ne L.property (Ne.symm hLn)
    have hLr : (1 : ℝ) < (L : ℕ) := by exact_mod_cast hLgt
    have hL0 : (0 : ℝ) < (L : ℕ) := lt_trans zero_lt_one hLr
    have hlogL : 0 < Real.log ((L : ℕ) : ℝ) := Real.log_pos hLr
    have hcard : (Fintype.card ↥(Finset.Icc (1 : ℕ) (L : ℕ)) : ℝ) = (L : ℕ) := by
      simp only [Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel]
    have hlog2L : Real.log 2 ≤ Real.log ((L : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hLgt)
    have hinv : (Real.log ((L : ℕ) : ℝ))⁻¹ ≤ (Real.log 2)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hlog2 hlog2L
    calc
      _ ≤ ∑ _i : ↥(Finset.Icc (1 : ℕ) (L : ℕ)),
          (((L : ℕ) : ℝ) * Real.log ((L : ℕ) : ℝ))⁻¹ * (2 * (harmonic (L : ℕ) : ℝ)) :=
        Finset.sum_le_sum (fun i _ => change_matrix_row_sq_le L i)
      _ = 2 * (harmonic (L : ℕ) : ℝ) / Real.log ((L : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        field_simp [hL0.ne', hlogL.ne']
      _ ≤ 2 * (1 + Real.log ((L : ℕ) : ℝ)) / Real.log ((L : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log (L : ℕ)) (by norm_num)) hlogL.le
      _ = 2 * (1 + (Real.log ((L : ℕ) : ℝ))⁻¹) := by
        field_simp [hlogL.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hinv) (by norm_num)

@[expose] noncomputable def realStepDot {d : ℕ} (a b : Fin d × Bool) : ℝ :=
  ∑ r : Fin d, (stepDisplacement a r : ℝ) * (stepDisplacement b r : ℝ)

theorem realStepDot_comm {d : ℕ} (a b : Fin d × Bool) : realStepDot a b = realStepDot b a := by
  unfold realStepDot
  apply Finset.sum_congr rfl
  intro r _
  exact mul_comm _ _

theorem stepDisplacement_bool_not {d : ℕ} (a : Fin d × Bool) (r : Fin d) :
    stepDisplacement (a.1, !a.2) r = -stepDisplacement a r := by
  rcases a with ⟨i, b⟩
  cases b <;> by_cases h : r = i <;> simp [stepDisplacement, h]

theorem realStepDot_bool_not_left {d : ℕ} (a b : Fin d × Bool) :
    realStepDot (a.1, !a.2) b = -realStepDot a b := by
  unfold realStepDot
  simp_rw [stepDisplacement_bool_not, Int.cast_neg, neg_mul]
  rw [Finset.sum_neg_distrib]

theorem realStepDot_bool_not_right {d : ℕ} (a b : Fin d × Bool) :
    realStepDot a (b.1, !b.2) = -realStepDot a b := by
  rw [realStepDot_comm, realStepDot_bool_not_left, realStepDot_comm b a]

theorem realStepDot_eq {d : ℕ} (a b : Fin d × Bool) :
    realStepDot a b = if a.1 = b.1 then
      (if a.2 then (1 : ℝ) else -1) * (if b.2 then (1 : ℝ) else -1) else 0 := by
  unfold realStepDot
  rw [Finset.sum_eq_single a.1]
  · by_cases h : a.1 = b.1
    · cases ha : a.2 <;> cases hb : b.2 <;> simp [stepDisplacement, h, ha, hb]
    · simp [stepDisplacement, h]
  · intro r _ hr
    simp only [stepDisplacement, Pi.single_apply, hr, ite_false, Int.cast_zero, zero_mul]
  · intro ha
    exact False.elim (ha (Finset.mem_univ _))

theorem realStepDot_sq_le_one {d : ℕ} (a b : Fin d × Bool) : (realStepDot a b) ^ (2 : ℕ) ≤ 1 := by
  rw [realStepDot_eq]
  by_cases h : a.1 = b.1
  · rw [ite_eq_left h]
    cases ha : a.2 <;> cases hb : b.2 <;> norm_num [ha, hb]
  · rw [ite_eq_right h]
    norm_num

@[expose] def flipStepCoordinate {ι : Type*} [DecidableEq ι] {d : ℕ} (p : ι) :
    (ι → Fin d × Bool) ≃ (ι → Fin d × Bool) where
  toFun s j := if j = p then ((s j).1, !(s j).2) else s j
  invFun s j := if j = p then ((s j).1, !(s j).2) else s j
  left_inv s := by
    funext j
    by_cases h : j = p <;> simp only [h, ite_true, ite_false, Bool.not_not, Prod.eta]
  right_inv s := by
    funext j
    by_cases h : j = p <;> simp only [h, ite_true, ite_false, Bool.not_not, Prod.eta]

theorem flipStepCoordinate_self {ι : Type*} [DecidableEq ι] {d : ℕ}
    (p : ι) (s : ι → Fin d × Bool) : flipStepCoordinate p s p = ((s p).1, !(s p).2) := by
  exact ite_eq_left rfl

theorem flipStepCoordinate_ne {ι : Type*} [DecidableEq ι] {d : ℕ}
    (p : ι) (s : ι → Fin d × Bool) {j : ι} (h : j ≠ p) : flipStepCoordinate p s j = s j := by
  exact ite_eq_right h

/-- Negating the one step that occurs in just the first factor cancels the finite sum. -/
theorem sum_step_dot_cross_eq_zero_of_isolated {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (i j k l : ι) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) :
    (∑ s : ι → Fin d × Bool, realStepDot (s i) (s j) * realStepDot (s k) (s l)) = 0 := by
  let F (s : ι → Fin d × Bool) : ℝ := realStepDot (s i) (s j) * realStepDot (s k) (s l)
  have hodd (s : ι → Fin d × Bool) : F (flipStepCoordinate i s) = -F s := by
    change realStepDot (flipStepCoordinate i s i) (flipStepCoordinate i s j) *
      realStepDot (flipStepCoordinate i s k) (flipStepCoordinate i s l) = -F s
    rw [flipStepCoordinate_self, flipStepCoordinate_ne i s hij.symm,
      flipStepCoordinate_ne i s hik.symm, flipStepCoordinate_ne i s hil.symm,
      realStepDot_bool_not_left, neg_mul]
  have he := (flipStepCoordinate (d := d) i).sum_comp F
  rw [Finset.sum_congr rfl (fun s _ => hodd s), Finset.sum_neg_distrib] at he
  change - (∑ s, F s) = ∑ s, F s at he
  change (∑ s, F s) = 0
  linarith only [he]

/-- Distinct unordered pairs of off-diagonal steps have zero cross sum. -/
theorem sum_step_dot_cross_eq_zero_of_unmatched {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (i j k l : ι) (hij : i ≠ j) (hf : ¬(i = k ∧ j = l)) (hr : ¬(i = l ∧ j = k)) :
    (∑ s : ι → Fin d × Bool, realStepDot (s i) (s j) * realStepDot (s k) (s l)) = 0 := by
  by_cases hik : i = k
  · subst k
    have hjl : j ≠ l := fun he => hf ⟨rfl, he⟩
    calc
      _ = ∑ s : ι → Fin d × Bool, realStepDot (s j) (s i) * realStepDot (s i) (s l) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [realStepDot_comm (s i) (s j)]
      _ = 0 := sum_step_dot_cross_eq_zero_of_isolated j i i l hij.symm hij.symm hjl
  · by_cases hil : i = l
    · subst l
      have hjk : j ≠ k := fun he => hr ⟨rfl, he⟩
      calc
        _ = ∑ s : ι → Fin d × Bool, realStepDot (s j) (s i) * realStepDot (s k) (s i) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [realStepDot_comm (s i) (s j)]
        _ = 0 := sum_step_dot_cross_eq_zero_of_isolated j i k i hij.symm hjk hij.symm
    · exact sum_step_dot_cross_eq_zero_of_isolated i j k l hij hik hil

theorem sum_step_dot_sq_le_card {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (i j : ι) :
    (∑ s : ι → Fin d × Bool, (realStepDot (s i) (s j)) ^ (2 : ℕ)) ≤
      (Fintype.card (ι → Fin d × Bool) : ℝ) := by
  calc
    _ ≤ ∑ _s : ι → Fin d × Bool, (1 : ℝ) :=
      Finset.sum_le_sum (fun s _ => realStepDot_sq_le_one (s i) (s j))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- In the second-moment expansion, only a pair and its reversal can contribute. -/
theorem weighted_step_pair_cross_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (A : ι → ι → ℝ) (hdiag : ∀ i, A i i = 0) (hsym : ∀ i j, A i j = A j i)
    (p q : ι × ι) :
    A p.1 p.2 * A q.1 q.2 *
        (∑ s : ι → Fin d × Bool, realStepDot (s p.1) (s p.2) * realStepDot (s q.1) (s q.2)) ≤
      (if q = p then (A p.1 p.2) ^ (2 : ℕ) * (Fintype.card (ι → Fin d × Bool) : ℝ) else 0) +
      (if q = p.swap then (A p.1 p.2) ^ (2 : ℕ) * (Fintype.card (ι → Fin d × Bool) : ℝ) else 0) := by
  by_cases hp : p.1 = p.2
  · rw [hp, hdiag, zero_mul, zero_mul]
    positivity
  · by_cases hq : q = p
    · subst q
      rw [ite_eq_left rfl, ite_eq_right (show p ≠ p.swap from fun he => hp (congrArg Prod.fst he)), add_zero]
      have hle := mul_le_mul_of_nonneg_left (sum_step_dot_sq_le_card (d := d) p.1 p.2) (sq_nonneg (A p.1 p.2))
      simp_rw [pow_two] at hle
      simpa only [pow_two] using hle
    · by_cases hs : q = p.swap
      · subst q
        rw [ite_eq_right hq, ite_eq_left rfl, zero_add]
        change A p.1 p.2 * A p.2 p.1 * (∑ s : ι → Fin d × Bool,
          realStepDot (s p.1) (s p.2) * realStepDot (s p.2) (s p.1)) ≤ _
        rw [← hsym p.1 p.2]
        have he : (∑ s : ι → Fin d × Bool,
            realStepDot (s p.1) (s p.2) * realStepDot (s p.2) (s p.1)) =
              ∑ s : ι → Fin d × Bool, (realStepDot (s p.1) (s p.2)) ^ (2 : ℕ) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [realStepDot_comm (s p.2) (s p.1), pow_two]
        rw [he]
        simpa only [pow_two] using mul_le_mul_of_nonneg_left
          (sum_step_dot_sq_le_card (d := d) p.1 p.2) (sq_nonneg (A p.1 p.2))
      · rw [ite_eq_right hq, ite_eq_right hs, zero_add,
          sum_step_dot_cross_eq_zero_of_unmatched p.1 p.2 q.1 q.2 hp (by
            rintro ⟨h1, h2⟩
            exact hq (Prod.ext h1.symm h2.symm)) (by
            rintro ⟨h1, h2⟩
            exact hs (Prod.ext h2.symm h1.symm)), mul_zero]

/-- A finite expansion with the ordered-pair multiplicity kept explicit. -/
theorem finite_step_quadratic_second_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (A : ι → ι → ℝ) (hdiag : ∀ i, A i i = 0) (hsym : ∀ i j, A i j = A j i) :
    (∑ s : ι → Fin d × Bool,
      (∑ p : ι × ι, A p.1 p.2 * realStepDot (s p.1) (s p.2)) ^ (2 : ℕ)) ≤
        2 * (Fintype.card (ι → Fin d × Bool) : ℝ) *
          ∑ p : ι × ι, (A p.1 p.2) ^ (2 : ℕ) := by
  have hexpand (s : ι → Fin d × Bool) :
      (∑ p : ι × ι, A p.1 p.2 * realStepDot (s p.1) (s p.2)) ^ (2 : ℕ) =
        ∑ p : ι × ι, ∑ q : ι × ι, A p.1 p.2 * A q.1 q.2 *
          (realStepDot (s p.1) (s p.2) * realStepDot (s q.1) (s q.2)) := by
    rw [pow_two, Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  calc
    _ = ∑ p : ι × ι, ∑ q : ι × ι, A p.1 p.2 * A q.1 q.2 *
        (∑ s : ι → Fin d × Bool, realStepDot (s p.1) (s p.2) * realStepDot (s q.1) (s q.2)) := by
      simp_rw [hexpand]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum]
    _ ≤ ∑ p : ι × ι, ∑ q : ι × ι,
        ((if q = p then (A p.1 p.2) ^ (2 : ℕ) * (Fintype.card (ι → Fin d × Bool) : ℝ) else 0) +
        (if q = p.swap then (A p.1 p.2) ^ (2 : ℕ) * (Fintype.card (ι → Fin d × Bool) : ℝ) else 0)) :=
      Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q _ => weighted_step_pair_cross_le A hdiag hsym p q))
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [← two_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring

theorem block_quadratic_first_as_steps {d : ℕ} (hd : 0 < d) (L : ℕ+) (s : WalkSteps d (L : ℕ)) :
    walkPinningBlockQuadraticForm hd L s 1 (by simp) =
      -(∑ p : ↥(Finset.Icc (1 : ℕ) (L : ℕ)) × ↥(Finset.Icc (1 : ℕ) (L : ℕ)),
        walkPinningChangeMatrixEntry L p.1 p.2 *
          realStepDot (s ((timeIndexEquiv (L : ℕ)).symm p.1)) (s ((timeIndexEquiv (L : ℕ)).symm p.2))) := by
  unfold walkPinningBlockQuadraticForm
  dsimp only
  rw [Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  unfold realStepDot
  apply Finset.sum_congr rfl
  intro r _
  simp only [PNat.one_coe, Nat.sub_self, zero_mul, zero_add]
  change ((walkPositionAt hd s i.val (Finset.mem_Icc.mp i.property).2 r -
      walkPositionAt hd s (i.val - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp i.property).2) r : ℤ) : ℝ) *
    ((walkPositionAt hd s j.val (Finset.mem_Icc.mp j.property).2 r -
      walkPositionAt hd s (j.val - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp j.property).2) r : ℤ) : ℝ) = _
  rw [walkPositionAt_increment hd s (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp i.property).1),
    walkPositionAt_increment hd s (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp j.property).1)]
  rfl

/-- The approved second moment, reduced to the explicitly proved walk cancellation. -/
theorem block_quadratic_second_moment_le_matrix {d : ℕ} (hd : 0 < d) (L : ℕ+) :
    (∑ s : WalkSteps d (L : ℕ),
      (walkPinningBlockQuadraticForm hd L s 1 (by simp)) ^ (2 : ℕ)) /
        (2 * (d : ℝ)) ^ (L : ℕ) ≤
      2 * ∑ i : ↥(Finset.Icc (1 : ℕ) (L : ℕ)),
        ∑ j : ↥(Finset.Icc (1 : ℕ) (L : ℕ)), (walkPinningChangeMatrixEntry L i j) ^ (2 : ℕ) := by
  let e : WalkSteps d (L : ℕ) ≃ (↥(Finset.Icc (1 : ℕ) (L : ℕ)) → Fin d × Bool) :=
    Equiv.arrowCongr (timeIndexEquiv (L : ℕ)) (Equiv.refl (Fin d × Bool))
  let F (t : ↥(Finset.Icc (1 : ℕ) (L : ℕ)) → Fin d × Bool) : ℝ :=
    ∑ p : ↥(Finset.Icc (1 : ℕ) (L : ℕ)) × ↥(Finset.Icc (1 : ℕ) (L : ℕ)),
      walkPinningChangeMatrixEntry L p.1 p.2 * realStepDot (t p.1) (t p.2)
  have hc : (Fintype.card (↥(Finset.Icc (1 : ℕ) (L : ℕ)) → Fin d × Bool) : ℝ) =
      (2 * (d : ℝ)) ^ (L : ℕ) := by
    rw [← Fintype.card_congr e]
    exact card_walkSteps d (L : ℕ)
  have hsum : (∑ s : WalkSteps d (L : ℕ),
      (walkPinningBlockQuadraticForm hd L s 1 (by simp)) ^ (2 : ℕ)) =
        ∑ t : ↥(Finset.Icc (1 : ℕ) (L : ℕ)) → Fin d × Bool, (F t) ^ (2 : ℕ) := by
    calc
      _ = ∑ s : WalkSteps d (L : ℕ), (F (e s)) ^ (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [block_quadratic_first_as_steps, neg_sq]
        rfl
      _ = _ := e.sum_comp (fun t => (F t) ^ (2 : ℕ))
  have hbound := finite_step_quadratic_second_moment_le (d := d)
    (walkPinningChangeMatrixEntry L) (walkPinningChangeMatrixEntry_diag L)
    (walkPinningChangeMatrixEntry_comm L)
  rw [Fintype.sum_prod_type, hc] at hbound
  change (∑ t, (F t) ^ (2 : ℕ)) ≤ _ at hbound
  rw [hsum]
  have hden : 0 < (2 * (d : ℝ)) ^ (L : ℕ) := pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hd)) _
  apply (div_le_iff₀ hden).mpr
  exact hbound.trans_eq (by ring)

theorem uniform_walk_pinning_block_quadratic_second_moment :
    ∀ (d : ℕ) (hd : 0 < d),
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ+,
        (∑ s : WalkSteps d (L : ℕ),
          (walkPinningBlockQuadraticForm hd L s 1 (by simp)) ^ (2 : ℕ)) /
          (2 * (d : ℝ)) ^ (L : ℕ) ≤ C := by
  intro d hd
  refine ⟨4 * (1 + (Real.log 2)⁻¹), by positivity, ?_⟩
  intro L
  calc
    _ ≤ 2 * ∑ i : ↥(Finset.Icc (1 : ℕ) (L : ℕ)),
        ∑ j : ↥(Finset.Icc (1 : ℕ) (L : ℕ)), (walkPinningChangeMatrixEntry L i j) ^ (2 : ℕ) :=
      block_quadratic_second_moment_le_matrix hd L
    _ ≤ 2 * (2 * (1 + (Real.log 2)⁻¹)) :=
      mul_le_mul_of_nonneg_left (change_matrix_square_sum_uniform L) (by norm_num)
    _ = _ := by ring

end
end LeanPractice.PathOverlap.Providers
