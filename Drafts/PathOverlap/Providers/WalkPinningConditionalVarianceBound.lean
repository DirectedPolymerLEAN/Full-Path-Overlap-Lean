module

public import LeanPractice.PathOverlap.WalkPinningConditionalLaws
import Mathlib.Logic.Equiv.Fintype
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Finite returning-walk moment identities used in the variance proof.
These are ordinary auxiliary results, not either frozen asymptotic estimate. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal
public section

/-- Any two injective finite time samples have the same returning-walk sum. -/
theorem sum_return_bridge_sample_eq {d N m : ℕ} (hd : 0 < d)
    (i j : Fin m → Fin N) (hi : Function.Injective i) (hj : Function.Injective j)
    (F : WalkSteps d m → ℝ) :
    (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0 then F (fun a => s (i a)) else 0) =
      ∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0 then F (fun a => s (j a)) else 0 := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair i j hi hj
  have h := sum_return_bridge_reindex hd e
    (fun s : WalkSteps d N => F (fun a => s (i a)))
  have hF (s : WalkSteps d N) : F (fun a => s (e (i a))) = F (fun a => s (j a)) := by
    apply congrArg F
    funext a
    rw [he a]
  simp_rw [hF] at h
  exact h.symm

/-- A square of a step inner product has the same sum for every distinct time pair. -/
theorem sum_return_bridge_dot_sq_eq {d N : ℕ} (hd : 0 < d)
    (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l) :
    (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0 then (realStepDot (s i) (s j)) ^ 2 else 0) =
      ∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0 then (realStepDot (s k) (s l)) ^ 2 else 0 := by
  let f : Fin 2 → Fin N := ![i, j]
  let g : Fin 2 → Fin N := ![k, l]
  have hf : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hij h).elim
    · exact (hij h.symm).elim
    · rfl
  have hg : Function.Injective g := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hkl h).elim
    · exact (hkl h.symm).elim
    · rfl
  exact sum_return_bridge_sample_eq hd f g hf hg
    (fun s : WalkSteps d 2 => (realStepDot (s 0) (s 1)) ^ 2)

/-- The shared-index fourth moment does not depend on the other free distinct index. -/
theorem sum_return_bridge_shared_dot_eq {d N : ℕ} (hd : 0 < d)
    (i j k l : Fin N) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0
        then realStepDot (s i) (s j) * realStepDot (s i) (s k) else 0) =
      ∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0
          then realStepDot (s i) (s j) * realStepDot (s i) (s l) else 0 := by
  have h := sum_return_bridge_reindex hd (Equiv.swap k l)
    (fun s : WalkSteps d N => realStepDot (s i) (s j) * realStepDot (s i) (s k))
  simpa only [Equiv.swap_apply_of_ne_of_ne hik hil,
    Equiv.swap_apply_of_ne_of_ne hjk hjl, Equiv.swap_apply_left] using h.symm

/-- The shared-index fourth moment follows by multiplying the exact zero-sum identity. -/
theorem sum_return_bridge_shared_dot_identity {d N : ℕ} (hd : 0 < d) (hN : 3 ≤ N)
    (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ((N : ℝ) - 2) *
        (∑ s : WalkSteps d N,
          if walkPositionAt hd s N le_rfl = 0
            then realStepDot (s i) (s j) * realStepDot (s i) (s k) else 0) +
      (∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0 then (realStepDot (s i) (s j)) ^ 2 else 0) =
      (∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0 then (1 : ℝ) else 0) / ((N : ℝ) - 1) := by
  let C : ℝ := ∑ s : WalkSteps d N,
    if walkPositionAt hd s N le_rfl = 0
      then realStepDot (s i) (s j) * realStepDot (s i) (s k) else 0
  let B : ℝ := ∑ s : WalkSteps d N,
    if walkPositionAt hd s N le_rfl = 0 then (realStepDot (s i) (s j)) ^ 2 else 0
  let R : ℝ := ∑ s : WalkSteps d N,
    if walkPositionAt hd s N le_rfl = 0 then (1 : ℝ) else 0
  let f (l : Fin N) : ℝ := ∑ s : WalkSteps d N,
    if walkPositionAt hd s N le_rfl = 0
      then realStepDot (s i) (s j) * realStepDot (s i) (s l) else 0
  have htotal : ∑ l : Fin N, f l = 0 := by
    dsimp only [f]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : walkPositionAt hd s N le_rfl = 0
    · simp only [ite_eq_left hs]
      rw [← Finset.mul_sum, sum_step_dot_of_return hd s hs i, mul_zero]
    · simp only [ite_eq_right hs, Finset.sum_const_zero]
  have hfi : f i = -R / ((N : ℝ) - 1) := by
    dsimp only [f]
    simp only [realStepDot_self, mul_one]
    exact sum_return_bridge_dot_exact hd (by omega) i j hij
  have hfj : f j = B := by simp only [f, B, pow_two]
  have hjmem : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hoff : ∑ l ∈ (Finset.univ.erase i).erase j, f l = ((N - 2 : ℕ) : ℝ) * C := by
    calc
      _ = ∑ _l ∈ (Finset.univ.erase i).erase j, C := by
        apply Finset.sum_congr rfl
        intro l hl
        have hl' := Finset.mem_erase.mp hl
        have hli := (Finset.mem_erase.mp hl'.2).1
        exact (sum_return_bridge_shared_dot_eq hd i j k l hik hli.symm hjk hl'.1.symm).symm
      _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hjmem,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.sub_sub]
  have h1 := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ i)
  have h2 := Finset.sum_erase_add (s := Finset.univ.erase i) f hjmem
  rw [hfi, htotal, neg_div] at h1
  rw [hoff, hfj, Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat] at h2
  change ((N : ℝ) - 2) * C + B = R / ((N : ℝ) - 1)
  linarith only [h1, h2]

/-- A squared inner-product sum lies between zero and the returning-walk mass. -/
theorem sum_return_bridge_dot_sq_bounds {d N : ℕ} (hd : 0 < d) (i j : Fin N) :
    0 ≤ (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0 then (realStepDot (s i) (s j)) ^ 2 else 0) ∧
      (∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0 then (realStepDot (s i) (s j)) ^ 2 else 0) ≤
      ∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0 then (1 : ℝ) else 0 := by
  constructor
  · apply Finset.sum_nonneg
    intro s _
    split_ifs
    · exact sq_nonneg _
    · exact le_refl 0
  · apply Finset.sum_le_sum
    intro s _
    split_ifs
    · exact realStepDot_sq_le_one _ _
    · exact le_refl 0

/-- The shared-index fourth moment has the inverse-square upper bound before normalization. -/
theorem sum_return_bridge_shared_dot_le {d N : ℕ} (hd : 0 < d) (hN : 3 ≤ N)
    (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0
        then realStepDot (s i) (s j) * realStepDot (s i) (s k) else 0) ≤
      ((∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0 then (1 : ℝ) else 0) /
          ((N : ℝ) - 1)) / ((N : ℝ) - 2) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (show 2 < N by omega)
  apply (le_div_iff₀ (sub_pos.mpr hNr)).mpr
  have h := sum_return_bridge_shared_dot_identity hd hN i j k hij hik hjk
  have hB := (sum_return_bridge_dot_sq_bounds hd i j).1
  linarith only [h, hB]

/-- The shared-index fourth moment also has the complementary lower bound. -/
theorem sum_return_bridge_shared_dot_ge {d N : ℕ} (hd : 0 < d) (hN : 3 ≤ N)
    (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    -((∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0 then (1 : ℝ) else 0) / ((N : ℝ) - 1)) ≤
      ∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0
          then realStepDot (s i) (s j) * realStepDot (s i) (s k) else 0 := by
  let C : ℝ := ∑ s : WalkSteps d N,
    if walkPositionAt hd s N le_rfl = 0
      then realStepDot (s i) (s j) * realStepDot (s i) (s k) else 0
  let B : ℝ := ∑ s : WalkSteps d N,
    if walkPositionAt hd s N le_rfl = 0 then (realStepDot (s i) (s j)) ^ 2 else 0
  let R : ℝ := ∑ s : WalkSteps d N,
    if walkPositionAt hd s N le_rfl = 0 then (1 : ℝ) else 0
  let A : ℝ := R / ((N : ℝ) - 1)
  have hid := sum_return_bridge_shared_dot_identity hd hN i j k hij hik hjk
  change ((N : ℝ) - 2) * C + B = A at hid
  have hB := (sum_return_bridge_dot_sq_bounds hd i j).2
  change B ≤ R at hB
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    exact (sub_pos.mpr hn).ne'
  have hAR : A * ((N : ℝ) - 1) = R := div_mul_cancel₀ R hN1
  have hN2 : 0 < (N : ℝ) - 2 := by
    have hn : (2 : ℝ) < N := by exact_mod_cast (show 2 < N by omega)
    exact sub_pos.mpr hn
  change -A ≤ C
  apply (mul_le_mul_iff_right₀ hN2).mp
  calc
    ((N : ℝ) - 2) * (-A) = A - R := by nlinarith only [hAR]
    _ ≤ A - B := sub_le_sub_left hB A
    _ = ((N : ℝ) - 2) * C := by linarith only [hid]

/-- Reindexing preserves a product at four different slots when the last slot moves. -/
theorem sum_return_bridge_disjoint_dot_eq {d N : ℕ} (hd : 0 < d)
    (i j k l m : Fin N) (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) (hkl : k ≠ l) (hkm : k ≠ m) :
    (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0
        then realStepDot (s i) (s j) * realStepDot (s k) (s l) else 0) =
      ∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0
          then realStepDot (s i) (s j) * realStepDot (s k) (s m) else 0 := by
  have h := sum_return_bridge_reindex hd (Equiv.swap l m)
    (fun s : WalkSteps d N => realStepDot (s i) (s j) * realStepDot (s k) (s l))
  simpa only [Equiv.swap_apply_of_ne_of_ne hil him,
    Equiv.swap_apply_of_ne_of_ne hjl hjm, Equiv.swap_apply_of_ne_of_ne hkl hkm,
    Equiv.swap_apply_left] using h.symm

/-- Four distinct time slots satisfy the exact returning-walk zero-sum identity. -/
theorem sum_return_bridge_disjoint_dot_identity {d N : ℕ} (hd : 0 < d) (hN : 4 ≤ N)
    (i j k l : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ((N : ℝ) - 3) *
        (∑ s : WalkSteps d N,
          if walkPositionAt hd s N le_rfl = 0
            then realStepDot (s i) (s j) * realStepDot (s k) (s l) else 0) +
      2 * (∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0
          then realStepDot (s i) (s j) * realStepDot (s i) (s k) else 0) =
      (∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0 then (1 : ℝ) else 0) / ((N : ℝ) - 1) := by
  let C : ℝ := ∑ s : WalkSteps d N,
    if walkPositionAt hd s N le_rfl = 0
      then realStepDot (s i) (s j) * realStepDot (s i) (s k) else 0
  let D : ℝ := ∑ s : WalkSteps d N,
    if walkPositionAt hd s N le_rfl = 0
      then realStepDot (s i) (s j) * realStepDot (s k) (s l) else 0
  let R : ℝ := ∑ s : WalkSteps d N,
    if walkPositionAt hd s N le_rfl = 0 then (1 : ℝ) else 0
  let f (m : Fin N) : ℝ := ∑ s : WalkSteps d N,
    if walkPositionAt hd s N le_rfl = 0
      then realStepDot (s i) (s j) * realStepDot (s k) (s m) else 0
  have htotal : ∑ m : Fin N, f m = 0 := by
    dsimp only [f]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : walkPositionAt hd s N le_rfl = 0
    · simp only [ite_eq_left hs]
      rw [← Finset.mul_sum, sum_step_dot_of_return hd s hs k, mul_zero]
    · simp only [ite_eq_right hs, Finset.sum_const_zero]
  have hfi : f i = C := by
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : walkPositionAt hd s N le_rfl = 0
    · simp only [ite_eq_left hs]
      rw [realStepDot_comm (s k) (s i)]
    · simp only [ite_eq_right hs]
  have hfj : f j = C := by
    have h := sum_return_bridge_reindex hd (Equiv.swap i j)
      (fun s : WalkSteps d N => realStepDot (s i) (s j) * realStepDot (s i) (s k))
    have hp (s : WalkSteps d N) :
        realStepDot (s (Equiv.swap i j i)) (s (Equiv.swap i j j)) *
          realStepDot (s (Equiv.swap i j i)) (s (Equiv.swap i j k)) =
        realStepDot (s i) (s j) * realStepDot (s k) (s j) := by
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
        realStepDot_comm (s j) (s i), realStepDot_comm (s j) (s k)]
    simp_rw [hp] at h
    exact h
  have hfk : f k = -R / ((N : ℝ) - 1) := by
    dsimp only [f]
    simp only [realStepDot_self, mul_one]
    exact sum_return_bridge_dot_exact hd (by omega) i j hij
  have hjmem : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hkmem : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ _⟩⟩
  have hoff : ∑ m ∈ ((Finset.univ.erase i).erase j).erase k, f m =
      ((N - 3 : ℕ) : ℝ) * D := by
    calc
      _ = ∑ _m ∈ ((Finset.univ.erase i).erase j).erase k, D := by
        apply Finset.sum_congr rfl
        intro m hm
        have hmk := (Finset.mem_erase.mp hm).1
        have hmj := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        have hmi := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2).1
        exact (sum_return_bridge_disjoint_dot_eq hd i j k l m hil hmi.symm
          hjl hmj.symm hkl hmk.symm).symm
      _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hkmem,
          Finset.card_erase_of_mem hjmem, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.sub_sub, Nat.sub_sub]
  have h1 := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ i)
  have h2 := Finset.sum_erase_add (s := Finset.univ.erase i) f hjmem
  have h3 := Finset.sum_erase_add (s := (Finset.univ.erase i).erase j) f hkmem
  rw [hfi, htotal] at h1
  rw [hfj] at h2
  rw [hoff, hfk, neg_div, Nat.cast_sub (by omega : 3 ≤ N), Nat.cast_ofNat] at h3
  change ((N : ℝ) - 3) * D + 2 * C = R / ((N : ℝ) - 1)
  linarith only [h1, h2, h3]

/-- The four-distinct-index moment has an inverse-square upper bound before normalization. -/
theorem sum_return_bridge_disjoint_dot_le {d N : ℕ} (hd : 0 < d) (hN : 4 ≤ N)
    (i j k l : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0
        then realStepDot (s i) (s j) * realStepDot (s k) (s l) else 0) ≤
      (3 * ((∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0 then (1 : ℝ) else 0) / ((N : ℝ) - 1))) /
          ((N : ℝ) - 3) := by
  have hNr : (3 : ℝ) < N := by exact_mod_cast (show 3 < N by omega)
  apply (le_div_iff₀ (sub_pos.mpr hNr)).mpr
  have hD := sum_return_bridge_disjoint_dot_identity hd hN i j k l hij hik hil hjk hjl hkl
  have hC := sum_return_bridge_shared_dot_ge hd (by omega) i j k hij hik hjk
  linarith only [hD, hC]

/-- The actual one-interval law is the first half of the normalized returning-walk law. -/
theorem tilted_expectation_one_interval_eq_return_bridge {d r : ℕ}
    (hd : 0 < d) (hr : 0 < r) (F : WalkSteps d r → ℝ) :
    let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
    walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A
      (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1) F =
      ((∑ w : WalkSteps d (r + r),
        if walkPositionAt hd w (r + r) le_rfl = 0
          then F (fun j => w (Fin.castAdd r j)) else 0) / (2 * (d : ℝ)) ^ (r + r)) /
        walkCollisionProbability hd r := by
  dsimp only
  unfold walkPinningTiltedExpectation
  simp_rw [tilted_mass_singleton]
  simp only [Fin.val_zero, Nat.sub_zero, walkPositionAt_zero_time, sub_zero]
  calc
    _ = ((∑ s : WalkSteps d r,
        simpleWalkTransitionProbability hd r (walkPositionAt hd s r le_rfl) * F s) /
          (2 * (d : ℝ)) ^ r) / walkCollisionProbability hd r := by
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div, ← Finset.sum_div]
      ring
    _ = _ := by rw [average_collision_prefix_eq_return_bridge hd F]

/-- A nonempty simple-walk return ensemble has positive total count. -/
theorem sum_return_bridge_double_pos {d r : ℕ} (hd : 0 < d) :
    0 < ∑ w : WalkSteps d (r + r),
      if walkPositionAt hd w (r + r) le_rfl = 0 then (1 : ℝ) else 0 := by
  have h := average_return_bridge_eq_collision (r := r) hd
  have hp : 0 < (2 * (d : ℝ)) ^ (r + r) := pow_pos (by positivity) _
  apply (div_pos_iff_of_pos_right hp).mp
  rw [h]
  exact walkCollisionProbability_pos hd r

/-- Reflecting one spatial coordinate changes just that displacement coordinate's sign. -/
theorem stepDisplacement_axis_reflect {d : ℕ} (a : Fin d) (v : Fin d × Bool) (c : Fin d) :
    stepDisplacement (v.1, if v.1 = a then !v.2 else v.2) c =
      if c = a then -stepDisplacement v c else stepDisplacement v c := by
  rcases v with ⟨i, b⟩
  cases b <;> by_cases hci : c = i <;> by_cases hia : i = a <;>
    simp_all [stepDisplacement]

/-- The endpoint transforms by reflecting the same one spatial coordinate. -/
theorem walk_endpoint_axis_reflect {d N : ℕ} (hd : 0 < d) (a : Fin d)
    (s : WalkSteps d N) (c : Fin d) :
    walkPositionAt hd (fun i => ((s i).1, if (s i).1 = a then !(s i).2 else (s i).2)) N le_rfl c =
      if c = a then -walkPositionAt hd s N le_rfl c else walkPositionAt hd s N le_rfl c := by
  rw [walkPositionAt_endpoint_sum, walkPositionAt_endpoint_sum]
  simp only [Finset.sum_apply]
  simp_rw [stepDisplacement_axis_reflect]
  by_cases h : c = a
  · simp only [ite_eq_left h]
    rw [Finset.sum_neg_distrib]
  · simp only [ite_eq_right h]

/-- Reflection of one coordinate preserves the exact returning-walk sum. -/
theorem sum_return_bridge_axis_reflect {d N : ℕ} (hd : 0 < d) (a : Fin d)
    (F : WalkSteps d N → ℝ) :
    (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0
        then F (fun i => ((s i).1, if (s i).1 = a then !(s i).2 else (s i).2)) else 0) =
      ∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0 then F s else 0 := by
  let e : (Fin d × Bool) ≃ (Fin d × Bool) :=
    { toFun := fun v => (v.1, if v.1 = a then !v.2 else v.2)
      invFun := fun v => (v.1, if v.1 = a then !v.2 else v.2)
      left_inv := by
        intro v
        rcases v with ⟨i, b⟩
        by_cases h : i = a <;> simp [h]
      right_inv := by
        intro v
        rcases v with ⟨i, b⟩
        by_cases h : i = a <;> simp [h] }
  let E : WalkSteps d N ≃ WalkSteps d N := Equiv.arrowCongr (Equiv.refl _) e
  have hret (s : WalkSteps d N) :
      walkPositionAt hd (fun i => ((s i).1, if (s i).1 = a then !(s i).2 else (s i).2)) N le_rfl = 0 ↔
        walkPositionAt hd s N le_rfl = 0 := by
    constructor
    · intro h
      funext c
      have hc := congrFun h c
      rw [walk_endpoint_axis_reflect] at hc
      change _ = (0 : ℤ)
      by_cases hca : c = a
      · simpa only [ite_eq_left hca, Pi.zero_apply, neg_eq_zero] using hc
      · simpa only [ite_eq_right hca, Pi.zero_apply] using hc
    · intro h
      funext c
      rw [walk_endpoint_axis_reflect, h]
      simp only [Pi.zero_apply, neg_zero, ite_self]
  calc
    _ = ∑ s : WalkSteps d N,
        if walkPositionAt hd (E s) N le_rfl = 0 then F (E s) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      change (if walkPositionAt hd s N le_rfl = 0
        then F (fun i => ((s i).1, if (s i).1 = a then !(s i).2 else (s i).2)) else 0) =
        if walkPositionAt hd (fun i => ((s i).1, if (s i).1 = a then !(s i).2 else (s i).2)) N le_rfl = 0
          then F (fun i => ((s i).1, if (s i).1 = a then !(s i).2 else (s i).2)) else 0
      simp only [hret]
    _ = _ := Equiv.sum_comp E (fun s : WalkSteps d N =>
      if walkPositionAt hd s N le_rfl = 0 then F s else (0 : ℝ))

/-- A coordinate-odd observable has zero returning-walk sum. -/
theorem sum_return_bridge_reflect_odd {d N : ℕ} (hd : 0 < d) (a : Fin d)
    (F : WalkSteps d N → ℝ)
    (hF : ∀ s, F (fun i => ((s i).1, if (s i).1 = a then !(s i).2 else (s i).2)) = -F s) :
    (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0 then F s else 0) = 0 := by
  let S : ℝ := ∑ s : WalkSteps d N,
    if walkPositionAt hd s N le_rfl = 0 then F s else 0
  have h := sum_return_bridge_axis_reflect hd a F
  simp_rw [hF] at h
  have hn : (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0 then -F s else 0) = -S := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : walkPositionAt hd s N le_rfl = 0
    · simp only [ite_eq_left hs]
    · simp only [ite_eq_right hs, neg_zero]
  rw [hn] at h
  change S = 0
  change -S = S at h
  linarith only [h]

/-- Every increment is centered in each coordinate under the returning-walk event. -/
theorem sum_return_bridge_coordinate_eq_zero {d N : ℕ} (hd : 0 < d)
    (i : Fin N) (a : Fin d) :
    (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0 then (stepDisplacement (s i) a : ℝ) else 0) = 0 := by
  apply sum_return_bridge_reflect_odd hd a
  intro s
  rw [stepDisplacement_axis_reflect]
  simp only [ite_true, Int.cast_neg]

/-- Two different spatial coordinates have zero mixed second moment. -/
theorem sum_return_bridge_cross_coordinate_eq_zero {d N : ℕ} (hd : 0 < d)
    (i j : Fin N) (a b : Fin d) (hab : a ≠ b) :
    (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0
        then (stepDisplacement (s i) a : ℝ) * (stepDisplacement (s j) b : ℝ) else 0) = 0 := by
  apply sum_return_bridge_reflect_odd hd a
  intro s
  rw [stepDisplacement_axis_reflect, stepDisplacement_axis_reflect]
  simp only [ite_true, ite_eq_right hab.symm, Int.cast_neg, neg_mul]

/-- Permuting spatial axes permutes displacement coordinates in the inverse direction. -/
theorem stepDisplacement_axis_permute {d : ℕ} (e : Equiv.Perm (Fin d))
    (v : Fin d × Bool) (c : Fin d) :
    stepDisplacement (e v.1, v.2) c = stepDisplacement v (e.symm c) := by
  by_cases h : c = e v.1
  · simp only [stepDisplacement, Pi.single_apply, h, e.symm_apply_apply, ite_true]
  · have h' : e.symm c ≠ v.1 := by
      intro he
      apply h
      rw [← he, e.apply_symm_apply]
    simp only [stepDisplacement, Pi.single_apply, h, h', ite_false]

/-- The endpoint transforms by the inverse permutation of its coordinates. -/
theorem walk_endpoint_axis_permute {d N : ℕ} (hd : 0 < d)
    (e : Equiv.Perm (Fin d)) (s : WalkSteps d N) (c : Fin d) :
    walkPositionAt hd (fun i => (e (s i).1, (s i).2)) N le_rfl c =
      walkPositionAt hd s N le_rfl (e.symm c) := by
  rw [walkPositionAt_endpoint_sum, walkPositionAt_endpoint_sum]
  simp only [Finset.sum_apply]
  simp_rw [stepDisplacement_axis_permute]

/-- Permuting axes preserves the returning-walk sum of every finite real observable. -/
theorem sum_return_bridge_axis_permute {d N : ℕ} (hd : 0 < d)
    (e : Equiv.Perm (Fin d)) (F : WalkSteps d N → ℝ) :
    (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0 then F (fun i => (e (s i).1, (s i).2)) else 0) =
      ∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0 then F s else 0 := by
  let E : WalkSteps d N ≃ WalkSteps d N :=
    Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr e (Equiv.refl Bool))
  have hret (s : WalkSteps d N) :
      walkPositionAt hd (fun i => (e (s i).1, (s i).2)) N le_rfl = 0 ↔
        walkPositionAt hd s N le_rfl = 0 := by
    constructor
    · intro h
      funext c
      have hc := congrFun h (e c)
      rw [walk_endpoint_axis_permute, e.symm_apply_apply] at hc
      exact hc
    · intro h
      funext c
      rw [walk_endpoint_axis_permute, h]
      rfl
  calc
    _ = ∑ s : WalkSteps d N,
        if walkPositionAt hd (E s) N le_rfl = 0 then F (E s) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      change (if walkPositionAt hd s N le_rfl = 0 then F (fun i => (e (s i).1, (s i).2)) else 0) =
        if walkPositionAt hd (fun i => (e (s i).1, (s i).2)) N le_rfl = 0
          then F (fun i => (e (s i).1, (s i).2)) else 0
      simp only [hret]
    _ = _ := Equiv.sum_comp E (fun s : WalkSteps d N =>
      if walkPositionAt hd s N le_rfl = 0 then F s else (0 : ℝ))

/-- The same-coordinate second moment is independent of the choice of spatial axis. -/
theorem sum_return_bridge_coordinate_product_eq {d N : ℕ} (hd : 0 < d)
    (i j : Fin N) (a b : Fin d) :
    (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0
        then (stepDisplacement (s i) a : ℝ) * (stepDisplacement (s j) a : ℝ) else 0) =
      ∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0
          then (stepDisplacement (s i) b : ℝ) * (stepDisplacement (s j) b : ℝ) else 0 := by
  have h := sum_return_bridge_axis_permute hd (Equiv.swap a b)
    (fun s : WalkSteps d N => (stepDisplacement (s i) a : ℝ) * (stepDisplacement (s j) a : ℝ))
  have he : (Equiv.swap a b).symm a = b := by
    change Equiv.swap a b a = b
    exact Equiv.swap_apply_left a b
  simp_rw [stepDisplacement_axis_permute, he] at h
  exact h.symm

/-- The full coordinate covariance is its scalar trace divided by the dimension. -/
theorem sum_return_bridge_coordinate_covariance {d N : ℕ} (hd : 0 < d)
    (i j : Fin N) (a b : Fin d) :
    (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0
        then (stepDisplacement (s i) a : ℝ) * (stepDisplacement (s j) b : ℝ) else 0) =
      if a = b then
        (∑ s : WalkSteps d N,
          if walkPositionAt hd s N le_rfl = 0 then realStepDot (s i) (s j) else 0) / (d : ℝ)
      else 0 := by
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl]
    let C (c : Fin d) : ℝ := ∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0
        then (stepDisplacement (s i) c : ℝ) * (stepDisplacement (s j) c : ℝ) else 0
    have hsum : (∑ c : Fin d, C c) =
        ∑ s : WalkSteps d N,
          if walkPositionAt hd s N le_rfl = 0 then realStepDot (s i) (s j) else 0 := by
      dsimp only [C]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : walkPositionAt hd s N le_rfl = 0
      · simp only [ite_eq_left hs, realStepDot]
      · simp only [ite_eq_right hs, Finset.sum_const_zero]
    have hconst : (∑ c : Fin d, C c) = (d : ℝ) * C a := by
      calc
        _ = ∑ _c : Fin d, C a :=
          Finset.sum_congr rfl (fun c _ => sum_return_bridge_coordinate_product_eq hd i j c a)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    apply (eq_div_iff hdR).mpr
    change C a * (d : ℝ) = _
    rw [mul_comm, ← hconst, hsum]
  · rw [ite_eq_right hab]
    exact sum_return_bridge_cross_coordinate_eq_zero hd i j a b hab

/-- Distinct first-half time slots remain distinct in the full returning walk. -/
theorem castAdd_ne_of_ne {r t : ℕ} (i j : Fin r) (hij : i ≠ j) :
    Fin.castAdd t i ≠ Fin.castAdd t j := by
  intro h
  apply hij
  exact Fin.ext (congrArg (fun z : Fin (r + t) => z.val) h)

/-- The actual shared-index fourth moment in one prescribed interval is at most inverse length squared. -/
theorem tilted_expectation_one_interval_shared_dot_le {d r : ℕ}
    (hd : 0 < d) (hr : 3 ≤ r) (i j k : Fin r) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩}
    walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A
      (fun l _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp l.property).1)
      (fun s => realStepDot (s i) (s j) * realStepDot (s i) (s k)) ≤ 1 / (r : ℝ) ^ 2 := by
  let R : ℝ := ∑ w : WalkSteps d (r + r),
    if walkPositionAt hd w (r + r) le_rfl = 0 then (1 : ℝ) else 0
  let C : ℝ := ∑ w : WalkSteps d (r + r),
    if walkPositionAt hd w (r + r) le_rfl = 0 then
      realStepDot (w (Fin.castAdd r i)) (w (Fin.castAdd r j)) *
        realStepDot (w (Fin.castAdd r i)) (w (Fin.castAdd r k)) else 0
  let den : ℝ := (2 * (d : ℝ)) ^ (r + r)
  let q : ℝ := walkCollisionProbability hd r
  let x : ℝ := r
  have hx : (3 : ℝ) ≤ x := by
    change (3 : ℝ) ≤ (r : ℝ)
    exact_mod_cast hr
  have hx0 : 0 < x := by linarith only [hx]
  have hden : 0 < den := pow_pos (by positivity) _
  have hq : 0 < q := walkCollisionProbability_pos hd r
  have hR : R / den = q := average_return_bridge_eq_collision hd
  have hR0 : 0 ≤ R := (sum_return_bridge_double_pos hd).le
  have hraw := sum_return_bridge_shared_dot_le hd (by omega : 3 ≤ r + r)
    (Fin.castAdd r i) (Fin.castAdd r j) (Fin.castAdd r k)
    (castAdd_ne_of_ne i j hij) (castAdd_ne_of_ne i k hik) (castAdd_ne_of_ne j k hjk)
  simp only [Nat.cast_add] at hraw
  change C ≤ (R / (x + x - 1)) / (x + x - 2) at hraw
  have hprod : x ^ 2 ≤ (x + x - 1) * (x + x - 2) := by nlinarith only [hx]
  have hbound : C ≤ R / x ^ 2 := by
    calc
      C ≤ (R / (x + x - 1)) / (x + x - 2) := hraw
      _ = R / ((x + x - 1) * (x + x - 2)) := div_div _ _ _
      _ ≤ R / x ^ 2 := div_le_div_of_nonneg_left hR0 (sq_pos_of_pos hx0) hprod
  dsimp only
  rw [tilted_expectation_one_interval_eq_return_bridge hd (by omega)]
  change C / den / q ≤ 1 / x ^ 2
  calc
    _ ≤ (R / x ^ 2) / den / q :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hbound hden.le) hq.le
    _ = (R / den / q) / x ^ 2 := by ring
    _ = _ := by rw [hR, div_self hq.ne', one_div]

/-- The four-distinct-index moment in the actual interval law is at most three inverse length squared. -/
theorem tilted_expectation_one_interval_disjoint_dot_le {d r : ℕ}
    (hd : 0 < d) (hr : 4 ≤ r) (i j k l : Fin r) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩}
    walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A
      (fun m _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp m.property).1)
      (fun s => realStepDot (s i) (s j) * realStepDot (s k) (s l)) ≤ 3 / (r : ℝ) ^ 2 := by
  let R : ℝ := ∑ w : WalkSteps d (r + r),
    if walkPositionAt hd w (r + r) le_rfl = 0 then (1 : ℝ) else 0
  let D : ℝ := ∑ w : WalkSteps d (r + r),
    if walkPositionAt hd w (r + r) le_rfl = 0 then
      realStepDot (w (Fin.castAdd r i)) (w (Fin.castAdd r j)) *
        realStepDot (w (Fin.castAdd r k)) (w (Fin.castAdd r l)) else 0
  let den : ℝ := (2 * (d : ℝ)) ^ (r + r)
  let q : ℝ := walkCollisionProbability hd r
  let x : ℝ := r
  have hx : (4 : ℝ) ≤ x := by
    change (4 : ℝ) ≤ (r : ℝ)
    exact_mod_cast hr
  have hx0 : 0 < x := by linarith only [hx]
  have hden : 0 < den := pow_pos (by positivity) _
  have hq : 0 < q := walkCollisionProbability_pos hd r
  have hR : R / den = q := average_return_bridge_eq_collision hd
  have hR0 : 0 ≤ R := (sum_return_bridge_double_pos hd).le
  have hraw := sum_return_bridge_disjoint_dot_le hd (by omega : 4 ≤ r + r)
    (Fin.castAdd r i) (Fin.castAdd r j) (Fin.castAdd r k) (Fin.castAdd r l)
    (castAdd_ne_of_ne i j hij) (castAdd_ne_of_ne i k hik) (castAdd_ne_of_ne i l hil)
    (castAdd_ne_of_ne j k hjk) (castAdd_ne_of_ne j l hjl) (castAdd_ne_of_ne k l hkl)
  simp only [Nat.cast_add] at hraw
  change D ≤ (3 * (R / (x + x - 1))) / (x + x - 3) at hraw
  have hprod : x ^ 2 ≤ (x + x - 1) * (x + x - 3) := by nlinarith only [hx]
  have hbound : D ≤ 3 * R / x ^ 2 := by
    calc
      D ≤ (3 * (R / (x + x - 1))) / (x + x - 3) := hraw
      _ = (3 * R) / ((x + x - 1) * (x + x - 3)) := by rw [← mul_div_assoc, div_div]
      _ ≤ (3 * R) / x ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hR0) (sq_pos_of_pos hx0) hprod
  dsimp only
  rw [tilted_expectation_one_interval_eq_return_bridge hd (by omega)]
  change D / den / q ≤ 3 / x ^ 2
  calc
    _ ≤ (3 * R / x ^ 2) / den / q :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hbound hden.le) hq.le
    _ = 3 * (R / den / q) / x ^ 2 := by ring
    _ = _ := by rw [hR, div_self hq.ne', mul_one]


/-- The actual tilted expectation commutes with an arbitrary finite sum. -/
theorem tilted_expectation_sum {d N : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    (a : Fin (N + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (F : ι → WalkSteps d N → ℝ) :
    walkPinningTiltedExpectation hd a A hA (fun s => ∑ i, F i s) =
      ∑ i, walkPinningTiltedExpectation hd a A hA (F i) := by
  unfold walkPinningTiltedExpectation
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- A scalar on the left also factors out of the actual tilted expectation. -/
theorem tilted_expectation_const_mul {d N : ℕ} (hd : 0 < d)
    (a : Fin (N + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (c : ℝ) (F : WalkSteps d N → ℝ) :
    walkPinningTiltedExpectation hd a A hA (fun s => c * F s) =
      c * walkPinningTiltedExpectation hd a A hA F := by
  simpa only [mul_comm c] using tilted_expectation_mul_const hd a A hA F c

/-- Every step of the actual one-interval modified walk is centered. -/
theorem tilted_expectation_one_interval_coordinate_eq_zero {d r : ℕ}
    (hd : 0 < d) (hr : 0 < r) (i : Fin r) (a : Fin d) :
    let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
    walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A
      (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)
      (fun s => (stepDisplacement (s i) a : ℝ)) = 0 := by
  dsimp only
  rw [tilted_expectation_one_interval_eq_return_bridge hd hr,
    sum_return_bridge_coordinate_eq_zero, zero_div, zero_div]

/-- The actual interval coordinate covariance is its dot-product trace divided by dimension. -/
theorem tilted_expectation_one_interval_coordinate_trace {d r : ℕ}
    (hd : 0 < d) (hr : 0 < r) (i j : Fin r) (a b : Fin d) :
    let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
    let E := walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A
      (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)
    E (fun s => (stepDisplacement (s i) a : ℝ) * (stepDisplacement (s j) b : ℝ)) =
      if a = b then E (fun s => realStepDot (s i) (s j)) / (d : ℝ) else 0 := by
  dsimp only
  rw [tilted_expectation_one_interval_eq_return_bridge hd hr,
    tilted_expectation_one_interval_eq_return_bridge hd hr,
    sum_return_bridge_coordinate_covariance]
  by_cases hab : a = b
  · rw [ite_eq_left hab, ite_eq_left hab]
    ring
  · simp only [ite_eq_right hab, zero_div]

/-- The complete actual interval covariance, including equal time slots. -/
theorem tilted_expectation_one_interval_coordinate_covariance {d r : ℕ}
    (hd : 0 < d) (hr : 0 < r) (i j : Fin r) (a b : Fin d) :
    let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
    walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A
      (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)
      (fun s => (stepDisplacement (s i) a : ℝ) * (stepDisplacement (s j) b : ℝ)) =
      if a = b then (if i = j then 1 else -1 / (((r + r : ℕ) : ℝ) - 1)) / (d : ℝ) else 0 := by
  dsimp only
  rw [tilted_expectation_one_interval_coordinate_trace hd hr]
  by_cases hab : a = b
  · rw [ite_eq_left hab, ite_eq_left hab]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      simp_rw [realStepDot_self]
      rw [tilted_expectation_const]
    · rw [ite_eq_right hij, tilted_expectation_one_interval_step_dot hd hr i j hij]
  · rw [ite_eq_right hab, ite_eq_right hab]


/-- The actual interval fourth moment is bounded by pair matches plus a uniform inverse-square term. -/
theorem tilted_expectation_one_interval_fourth_match_bound {d r : ℕ}
    (hd : 0 < d) (hr : 0 < r) (i j k l : Fin r) (hij : i ≠ j) (hkl : k ≠ l) :
    let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
    let E := walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A
      (fun m _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp m.property).1)
    E (fun s => realStepDot (s i) (s j) * realStepDot (s k) (s l)) ≤
      (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0) +
        16 / (r : ℝ) ^ 2 := by
  dsimp only
  let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
  let E := walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A
    (fun m _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp m.property).1)
  change E (fun s => realStepDot (s i) (s j) * realStepDot (s k) (s l)) ≤ _
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have h16 : 0 ≤ 16 / (r : ℝ) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  have hone : E (fun s => realStepDot (s i) (s j) * realStepDot (s k) (s l)) ≤ 1 := by
    calc
      _ ≤ E (fun _ => 1) := tilted_expectation_mono hd _ A _ _ _ (fun s => by
        have h1 := realStepDot_sq_le_one (s i) (s j)
        have h2 := realStepDot_sq_le_one (s k) (s l)
        nlinarith only [h1, h2, sq_nonneg (realStepDot (s i) (s j) - realStepDot (s k) (s l))])
      _ = 1 := tilted_expectation_const hd _ A _ 1
  by_cases hsmall : r ≤ 3
  · have hr3 : (r : ℝ) ≤ 3 := by exact_mod_cast hsmall
    have hsize : (1 : ℝ) ≤ 16 / (r : ℝ) ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hrR)).mpr
      nlinarith only [hrR, hr3]
    have hd1 : (0 : ℝ) ≤ if i = k ∧ j = l then 1 else 0 := by split_ifs <;> norm_num
    have hd2 : (0 : ℝ) ≤ if i = l ∧ j = k then 1 else 0 := by split_ifs <;> norm_num
    linarith only [hone, hsize, hd1, hd2]
  have hr4 : 4 ≤ r := by omega
  have h13 : (1 : ℝ) / (r : ℝ) ^ 2 ≤ 16 / (r : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have h316 : (3 : ℝ) / (r : ℝ) ^ 2 ≤ 16 / (r : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  by_cases hmatch : i = k ∧ j = l
  · rw [ite_eq_left hmatch]
    split_ifs <;> linarith only [hone, h16]
  by_cases hrev : i = l ∧ j = k
  · rw [ite_eq_right hmatch, ite_eq_left hrev]
    linarith only [hone, h16]
  rw [ite_eq_right hmatch, ite_eq_right hrev, zero_add, zero_add]
  by_cases hik : i = k
  · subst k
    have hjl : j ≠ l := fun h => hmatch ⟨rfl, h⟩
    exact (tilted_expectation_one_interval_shared_dot_le hd (by omega) i j l hij hkl hjl).trans h13
  by_cases hil : i = l
  · subst l
    have hjk : j ≠ k := fun h => hrev ⟨rfl, h⟩
    have hp (s : WalkSteps d r) :
        realStepDot (s i) (s j) * realStepDot (s k) (s i) =
          realStepDot (s i) (s j) * realStepDot (s i) (s k) := by
      rw [realStepDot_comm (s k) (s i)]
    simp_rw [hp]
    exact (tilted_expectation_one_interval_shared_dot_le hd (by omega) i j k hij hkl.symm hjk).trans h13
  by_cases hjk : j = k
  · subst k
    have hp (s : WalkSteps d r) :
        realStepDot (s i) (s j) * realStepDot (s j) (s l) =
          realStepDot (s j) (s i) * realStepDot (s j) (s l) := by
      rw [realStepDot_comm (s i) (s j)]
    simp_rw [hp]
    exact (tilted_expectation_one_interval_shared_dot_le hd (by omega) j i l hij.symm hkl hil).trans h13
  by_cases hjl : j = l
  · subst l
    have hp (s : WalkSteps d r) :
        realStepDot (s i) (s j) * realStepDot (s k) (s j) =
          realStepDot (s j) (s i) * realStepDot (s j) (s k) := by
      rw [realStepDot_comm (s i) (s j), realStepDot_comm (s k) (s j)]
    simp_rw [hp]
    exact (tilted_expectation_one_interval_shared_dot_le hd (by omega) j i k hij.symm hjk hik).trans h13
  exact (tilted_expectation_one_interval_disjoint_dot_le hd hr4 i j k l hij hik hil hjk hjl hkl).trans h316

/-- The two finite match sums collapse to the diagonal and a prescribed reindexing. -/
theorem sum_two_pair_matches {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → ℝ) (t : ι → ι) (c : ℝ) :
    (∑ p : ι, ∑ q : ι, U p * U q *
      ((if q = p then 1 else 0) + (if q = t p then 1 else 0) + c)) =
      (∑ p : ι, U p ^ 2) + (∑ p : ι, U p * U (t p)) + c * (∑ p : ι, U p) ^ 2 := by
  have hp (p : ι) :
      (∑ q : ι, U p * U q *
        ((if q = p then 1 else 0) + (if q = t p then 1 else 0) + c)) =
      U p ^ 2 + U p * U (t p) + (c * U p) * (∑ q : ι, U q) := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  simp_rw [hp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Cauchy--Schwarz for every real matrix on a finite interval. -/
theorem matrix_sum_sq_le_card_mul_sq_sum {r : ℕ} (M : Fin r → Fin r → ℝ) :
    (∑ p : Fin r × Fin r, M p.1 p.2) ^ 2 ≤
      (r : ℝ) ^ 2 * ∑ p : Fin r × Fin r, (M p.1 p.2) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r × Fin r))
    (fun _ => (1 : ℝ)) (fun p => M p.1 p.2)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, pow_two] using h

/-- The finite match-kernel bound is controlled by eighteen times the matrix square sum. -/
theorem matrix_pair_match_bound {r : ℕ} (hr : 0 < r) (M : Fin r → Fin r → ℝ)
    (hM : ∀ i j, M i j = M j i) :
    (∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r,
      M p.1 p.2 * M q.1 q.2 *
        ((if q = p then 1 else 0) + (if q = p.swap then 1 else 0) + 16 / (r : ℝ) ^ 2)) ≤
      18 * ∑ p : Fin r × Fin r, (M p.1 p.2) ^ 2 := by
  rw [sum_two_pair_matches (fun p : Fin r × Fin r => M p.1 p.2) Prod.swap (16 / (r : ℝ) ^ 2)]
  have ht : (∑ p : Fin r × Fin r, M p.1 p.2 * M p.swap.1 p.swap.2) =
      ∑ p : Fin r × Fin r, (M p.1 p.2) ^ 2 := by
    apply Finset.sum_congr rfl
    intro p _
    change M p.1 p.2 * M p.2 p.1 = (M p.1 p.2) ^ 2
    rw [hM p.2 p.1, pow_two]
  rw [ht]
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hC := matrix_sum_sq_le_card_mul_sq_sum M
  have hdiv : (∑ p : Fin r × Fin r, M p.1 p.2) ^ 2 / (r : ℝ) ^ 2 ≤
      ∑ p : Fin r × Fin r, (M p.1 p.2) ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hrR)).mpr
    simpa only [mul_comm] using hC
  have h16 := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 16)
  have heq : 16 / (r : ℝ) ^ 2 * (∑ p : Fin r × Fin r, M p.1 p.2) ^ 2 =
      16 * ((∑ p : Fin r × Fin r, M p.1 p.2) ^ 2 / (r : ℝ) ^ 2) := by ring
  rw [heq]
  linarith only [h16]

/-- A nonnegative symmetric zero-diagonal quadratic form has a uniform interval second moment. -/
theorem tilted_expectation_one_interval_quadratic_sq_le {d r : ℕ}
    (hd : 0 < d) (hr : 0 < r) (M : Fin r → Fin r → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hM0 : ∀ i, M i i = 0) (hMsymm : ∀ i j, M i j = M j i) :
    let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
    walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A
      (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)
      (fun s => (∑ p : Fin r × Fin r, M p.1 p.2 * realStepDot (s p.1) (s p.2)) ^ 2) ≤
      18 * ∑ p : Fin r × Fin r, (M p.1 p.2) ^ 2 := by
  dsimp only
  let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
  let E := walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A
    (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)
  let U (p : Fin r × Fin r) : ℝ := M p.1 p.2
  have hsquare (s : WalkSteps d r) :
      (∑ p : Fin r × Fin r, U p * realStepDot (s p.1) (s p.2)) ^ 2 =
        ∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r,
          (U p * U q) * (realStepDot (s p.1) (s p.2) * realStepDot (s q.1) (s q.2)) := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  have heval : E (fun s => (∑ p : Fin r × Fin r, U p * realStepDot (s p.1) (s p.2)) ^ 2) =
      ∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r, U p * U q *
        E (fun s => realStepDot (s p.1) (s p.2) * realStepDot (s q.1) (s q.2)) := by
    dsimp only [E]
    simp_rw [hsquare, tilted_expectation_sum, tilted_expectation_const_mul]
  have hpoint (p q : Fin r × Fin r) :
      U p * U q * E (fun s => realStepDot (s p.1) (s p.2) * realStepDot (s q.1) (s q.2)) ≤
      U p * U q * ((if q = p then 1 else 0) + (if q = p.swap then 1 else 0) + 16 / (r : ℝ) ^ 2) := by
    by_cases hp : p.1 = p.2
    · have hz : U p = 0 := by dsimp only [U]; rw [hp, hM0]
      simp only [hz, zero_mul, le_refl]
    by_cases hq : q.1 = q.2
    · have hz : U q = 0 := by dsimp only [U]; rw [hq, hM0]
      simp only [hz, mul_zero, zero_mul, le_refl]
    have h := tilted_expectation_one_interval_fourth_match_bound hd hr p.1 p.2 q.1 q.2 hp hq
    have h1 : (p.1 = q.1 ∧ p.2 = q.2) ↔ q = p := by
      constructor
      · rintro ⟨h1, h2⟩
        exact Prod.ext h1.symm h2.symm
      · rintro rfl
        exact ⟨rfl, rfl⟩
    have h2 : (p.1 = q.2 ∧ p.2 = q.1) ↔ q = p.swap := by
      constructor
      · rintro ⟨h1, h2⟩
        exact Prod.ext h2.symm h1.symm
      · rintro rfl
        exact ⟨rfl, rfl⟩
    have h' : E (fun s => realStepDot (s p.1) (s p.2) * realStepDot (s q.1) (s q.2)) ≤
        (if q = p then 1 else 0) + (if q = p.swap then 1 else 0) + 16 / (r : ℝ) ^ 2 := by
      simpa only [h1, h2] using h
    exact mul_le_mul_of_nonneg_left h' (mul_nonneg (hM p.1 p.2) (hM q.1 q.2))
  change E (fun s => (∑ p : Fin r × Fin r, U p * realStepDot (s p.1) (s p.2)) ^ 2) ≤ _
  calc
    _ = _ := heval
    _ ≤ ∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r, U p * U q *
        ((if q = p then 1 else 0) + (if q = p.swap then 1 else 0) + 16 / (r : ℝ) ^ 2) :=
      Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q _ => hpoint p q))
    _ ≤ _ := matrix_pair_match_bound hr M hMsymm

/-- Centering can only lower this actual interval quadratic second moment. -/
theorem tilted_expectation_one_interval_quadratic_variance_le {d r : ℕ}
    (hd : 0 < d) (hr : 0 < r) (M : Fin r → Fin r → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hM0 : ∀ i, M i i = 0) (hMsymm : ∀ i j, M i j = M j i) :
    let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
    let E := walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A
      (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)
    let Q : WalkSteps d r → ℝ := fun s => ∑ p : Fin r × Fin r,
      M p.1 p.2 * realStepDot (s p.1) (s p.2)
    E (fun s => (Q s - E Q) ^ 2) ≤ 18 * ∑ p : Fin r × Fin r, (M p.1 p.2) ^ 2 := by
  dsimp only
  rw [tilted_expectation_centered_square]
  have h := tilted_expectation_one_interval_quadratic_sq_le hd hr M hM hM0 hMsymm
  dsimp only at h
  exact (sub_le_self _ (sq_nonneg _)).trans h


/-- A finite constant off-diagonal covariance kernel has this exact quadratic form. -/
theorem finite_constant_off_diagonal_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → ℝ) (c : ℝ) :
    (∑ i : ι, ∑ j : ι, U i * U j * (if i = j then 1 else -c)) =
      (1 + c) * (∑ i : ι, U i ^ 2) - c * (∑ i : ι, U i) ^ 2 := by
  have hp (i j : ι) : U i * U j * (if i = j then 1 else -c) =
      (if j = i then (1 + c) * U i ^ 2 else 0) - c * U i * U j := by
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl]
      ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      ring
  simp_rw [hp, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- The coordinate form of the actual single-interval covariance has no mixed-axis terms. -/
theorem finite_interval_coordinate_form {r d : ℕ} (U : Fin r → Fin d → ℝ) (t : ℝ) :
    (∑ p : Fin r × Fin d, ∑ q : Fin r × Fin d, U p.1 p.2 * U q.1 q.2 *
      (if p.2 = q.2 then (if p.1 = q.1 then 1 else -1 / t) / (d : ℝ) else 0)) =
      ((1 + 1 / t) / (d : ℝ)) * (∑ p : Fin r × Fin d, U p.1 p.2 ^ 2) -
        (1 / t / (d : ℝ)) * ∑ a : Fin d, (∑ i : Fin r, U i a) ^ 2 := by
  have hi (i : Fin r) (a : Fin d) :
      (∑ q : Fin r × Fin d, U i a * U q.1 q.2 *
        (if a = q.2 then (if i = q.1 then 1 else -1 / t) / (d : ℝ) else 0)) =
      (∑ j : Fin r, U i a * U j a * (if i = j then 1 else -(1 / t))) / (d : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hj (j : Fin r) :
        (∑ b : Fin d, U i a * U j b *
          (if a = b then (if i = j then 1 else -1 / t) / (d : ℝ) else 0)) =
        U i a * U j a * ((if i = j then 1 else -1 / t) / (d : ℝ)) := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [hj]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [neg_div]
    ring
  simp_rw [hi]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.sum_div, finite_constant_off_diagonal_form]
  have htot : (∑ a : Fin d, ∑ i : Fin r, U i a ^ 2) =
      ∑ p : Fin r × Fin d, U p.1 p.2 ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htot]
  ring

/-- Every linear combination of steps on a selected interval has a uniform second-moment bound in dimension three. -/
theorem tilted_expectation_one_interval_linear_sq_le {r : ℕ} (hr : 0 < r)
    (U : Fin r → Fin 3 → ℝ) :
    let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
    walkPinningTiltedExpectation (by decide : 0 < 3) (0 : Fin (r + 1)) A
      (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)
      (fun s => (∑ p : Fin r × Fin 3,
        U p.1 p.2 * (stepDisplacement (s p.1) p.2 : ℝ)) ^ 2) ≤
      ∑ p : Fin r × Fin 3, U p.1 p.2 ^ 2 := by
  dsimp only
  let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
  let E := walkPinningTiltedExpectation (by decide : 0 < 3) (0 : Fin (r + 1)) A
    (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)
  let t : ℝ := ((r + r : ℕ) : ℝ) - 1
  have hsq (s : WalkSteps 3 r) :
      (∑ p : Fin r × Fin 3, U p.1 p.2 * (stepDisplacement (s p.1) p.2 : ℝ)) ^ 2 =
      ∑ p : Fin r × Fin 3, ∑ q : Fin r × Fin 3, U p.1 p.2 * U q.1 q.2 *
        ((stepDisplacement (s p.1) p.2 : ℝ) * (stepDisplacement (s q.1) q.2 : ℝ)) := by
    rw [pow_two, Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  have heval : E (fun s => (∑ p : Fin r × Fin 3,
        U p.1 p.2 * (stepDisplacement (s p.1) p.2 : ℝ)) ^ 2) =
      ((1 + 1 / t) / 3) * (∑ p : Fin r × Fin 3, U p.1 p.2 ^ 2) -
        (1 / t / 3) * ∑ a : Fin 3, (∑ i : Fin r, U i a) ^ 2 := by
    have hcov (p q : Fin r × Fin 3) :
        E (fun s => (stepDisplacement (s p.1) p.2 : ℝ) *
          (stepDisplacement (s q.1) q.2 : ℝ)) =
        if p.2 = q.2 then (if p.1 = q.1 then 1 else -1 / t) / 3 else 0 := by
      exact tilted_expectation_one_interval_coordinate_covariance (by decide : 0 < 3) hr _ _ _ _
    change walkPinningTiltedExpectation (by decide : 0 < 3) _ A _ _ = _
    simp_rw [hsq, tilted_expectation_sum, tilted_expectation_const_mul]
    change (∑ p : Fin r × Fin 3, ∑ q : Fin r × Fin 3,
      U p.1 p.2 * U q.1 q.2 * E (fun s => (stepDisplacement (s p.1) p.2 : ℝ) *
        (stepDisplacement (s q.1) q.2 : ℝ))) = _
    simp_rw [hcov]
    exact finite_interval_coordinate_form U t

  have hrR : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have ht : 1 ≤ t := by dsimp only [t]; push_cast; linarith only [hrR]
  have htp : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hinv : 1 / t ≤ 1 := (div_le_one htp).mpr ht
  have hc : (1 + 1 / t) / 3 ≤ 1 := by linarith only [hinv]
  have hnonneg : 0 ≤ ∑ p : Fin r × Fin 3, U p.1 p.2 ^ 2 :=
    Finset.sum_nonneg (fun p _ => sq_nonneg _)
  have hsub : 0 ≤ (1 / t / 3) * ∑ a : Fin 3, (∑ i : Fin r, U i a) ^ 2 := by
    apply mul_nonneg
    · exact div_nonneg (div_nonneg zero_le_one htp.le) (by norm_num)
    · exact Finset.sum_nonneg (fun a _ => sq_nonneg _)
  change E (fun s => (∑ p : Fin r × Fin 3,
    U p.1 p.2 * (stepDisplacement (s p.1) p.2 : ℝ)) ^ 2) ≤ _
  rw [heval]
  exact (sub_le_self _ hsub).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hnonneg)


theorem linear_expectation_const {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hE : E (fun _ => 1) = 1) (c : ℝ) : E (fun _ => c) = c := by
  have hc : (fun _ : Ω => c) = c • (fun _ : Ω => (1 : ℝ)) := by
    funext ω
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  rw [hc, map_smul, hE, smul_eq_mul, mul_one]

theorem linear_expectation_add {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (F G : Ω → ℝ) :
    E (fun ω => F ω + G ω) = E F + E G := map_add E F G

theorem linear_expectation_sub {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (F G : Ω → ℝ) :
    E (fun ω => F ω - G ω) = E F - E G := map_sub E F G

theorem linear_expectation_const_mul {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (c : ℝ) (F : Ω → ℝ) : E (fun ω => c * F ω) = c * E F :=
  map_smul E c F

theorem linear_expectation_mul_const {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (F : Ω → ℝ) (c : ℝ) : E (fun ω => F ω * c) = E F * c := by
  simpa only [mul_comm c] using linear_expectation_const_mul E c F

theorem linear_expectation_sum {Ω ι : Type*} [Fintype ι]
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (F : ι → Ω → ℝ) :
    E (fun ω => ∑ i, F i ω) = ∑ i, E (F i) := by
  have hf : (fun ω => ∑ i, F i ω) = ∑ i, F i := by
    funext ω
    exact (Finset.sum_apply ω Finset.univ F).symm
  rw [hf]
  exact map_sum E F Finset.univ

theorem linear_expectation_mono {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hE : ∀ F : Ω → ℝ, (∀ ω, 0 ≤ F ω) → 0 ≤ E F)
    (F G : Ω → ℝ) (hFG : ∀ ω, F ω ≤ G ω) : E F ≤ E G := by
  have h := hE (fun ω => G ω - F ω) (fun ω => sub_nonneg.mpr (hFG ω))
  rw [linear_expectation_sub] at h
  exact sub_nonneg.mp h

/-- Every linear functional on a finite function space is its literal finite basis sum. -/
theorem finite_linear_expectation_eq_sum {Ω : Type*} [Fintype Ω]
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (F : Ω → ℝ) :
    E F = ∑ ω, F ω * E (Pi.single ω 1) := by
  have h := congrArg (fun f : Ω → ℝ => E f) (pi_eq_sum_univ' F)
  simpa only [map_sum, map_smul, smul_eq_mul] using h

/-- Finite linear expectations in independent variables commute. -/
theorem finite_linear_expectation_commute {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (R : (Ψ → ℝ) →ₗ[ℝ] ℝ) (F : Ω → Ψ → ℝ) :
    L (fun x => R (F x)) = R (fun y => L (fun x => F x y)) := by
  have hrx (x : Ω) : R (F x) = ∑ y, F x y * R (Pi.single y 1) :=
    finite_linear_expectation_eq_sum R (F x)
  have hly (y : Ψ) : L (fun x => F x y) = ∑ x, F x y * L (Pi.single x 1) :=
    finite_linear_expectation_eq_sum L (fun x => F x y)
  calc
    _ = ∑ x, R (F x) * L (Pi.single x 1) := finite_linear_expectation_eq_sum L _
    _ = ∑ x, (∑ y, F x y * R (Pi.single y 1)) * L (Pi.single x 1) := by simp_rw [hrx]
    _ = ∑ y, (∑ x, F x y * L (Pi.single x 1)) * R (Pi.single y 1) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ y, L (fun x => F x y) * R (Pi.single y 1) := by simp_rw [← hly]
    _ = _ := (finite_linear_expectation_eq_sum R _).symm

/-- The independent expectation of a separated product is the product of expectations. -/
theorem linear_expectation_independent_product {Ω Ψ : Type*}
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (R : (Ψ → ℝ) →ₗ[ℝ] ℝ) (F : Ω → ℝ) (G : Ψ → ℝ) :
    L (fun x => R (fun y => F x * G y)) = L F * R G := by
  simp_rw [linear_expectation_const_mul]
  exact linear_expectation_mul_const L F (R G)

/-- Centering a normalized linear expectation gives its usual variance identity. -/
theorem linear_expectation_centered_square {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hE : E (fun _ => 1) = 1) (F : Ω → ℝ) :
    E (fun ω => (F ω - E F) ^ 2) = E (fun ω => F ω ^ 2) - (E F) ^ 2 := by
  have hp (ω : Ω) : (F ω - E F) ^ 2 = F ω ^ 2 - (2 * E F) * F ω + (E F) ^ 2 := by ring
  simp_rw [hp, linear_expectation_add, linear_expectation_sub,
    linear_expectation_const_mul, linear_expectation_const E hE]
  ring

/-- A term centered in its first variable has zero independent covariance with every second-variable function. -/
theorem linear_expectation_independent_cross_zero {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (R : (Ψ → ℝ) →ₗ[ℝ] ℝ)
    (H : Ω → Ψ → ℝ) (G : Ψ → ℝ) (hH : ∀ y, L (fun x => H x y) = 0) :
    L (fun x => R (fun y => G y * H x y)) = 0 := by
  rw [finite_linear_expectation_commute]
  simp_rw [linear_expectation_const_mul, hH, mul_zero]
  exact map_zero R

/-- The exact independent square expansion used when joining two centered walk blocks. -/
theorem linear_expectation_independent_square_add {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (R : (Ψ → ℝ) →ₗ[ℝ] ℝ)
    (hL : L (fun _ => 1) = 1) (hR : R (fun _ => 1) = 1)
    (F : Ω → ℝ) (G : Ψ → ℝ) (H : Ω → Ψ → ℝ)
    (hG : R G = 0)
    (hHx : ∀ x, R (H x) = 0) (hHy : ∀ y, L (fun x => H x y) = 0) :
    L (fun x => R (fun y => (F x + G y + 2 * H x y) ^ 2)) =
      L (fun x => F x ^ 2) + R (fun y => G y ^ 2) +
        4 * L (fun x => R (fun y => H x y ^ 2)) := by
  have hp (x : Ω) (y : Ψ) :
      (F x + G y + 2 * H x y) ^ 2 =
        F x ^ 2 + G y ^ 2 + 4 * H x y ^ 2 + 2 * F x * G y +
          4 * F x * H x y + 4 * (G y * H x y) := by ring
  have hcross := linear_expectation_independent_cross_zero L R H G hHy
  simp_rw [hp, linear_expectation_add, linear_expectation_const_mul,
    linear_expectation_const R hR, hG, hHx, mul_zero]
  rw [linear_expectation_const L hL, linear_expectation_const L hL]
  rw [hcross]
  ring


/-- Restricting a linear second-moment bound to one coordinate keeps the same constant. -/
theorem linear_expectation_coordinate_linear_sq_le {Ω ι : Type*} [Fintype ι]
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Ω → ι → Fin 3 → ℝ)
    (hX : ∀ U : ι → Fin 3 → ℝ,
      E (fun x => (∑ p : ι × Fin 3, U p.1 p.2 * X x p.1 p.2) ^ 2) ≤
        ∑ p : ι × Fin 3, U p.1 p.2 ^ 2)
    (V : ι → ℝ) (a : Fin 3) :
    E (fun x => (∑ i : ι, V i * X x i a) ^ 2) ≤ ∑ i : ι, V i ^ 2 := by
  have h := hX (fun i c => if c = a then V i else 0)
  simpa only [Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h

/-- Expanding a finite bilinear form as a linear form in its second vector. -/
theorem finite_bilinear_as_linear {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : ι → κ → ℝ) (X : ι → Fin 3 → ℝ) (Y : κ → Fin 3 → ℝ) :
    (∑ q : κ × Fin 3, (∑ i : ι, M i q.1 * X i q.2) * Y q.1 q.2) =
      ∑ p : ι × κ, M p.1 p.2 * ∑ a : Fin 3, X p.1 a * Y p.2 a := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (f := fun a : Fin 3 => fun i : ι => M i _ * X i a * Y _ a)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Independent centered vector laws with linear second-moment constant one control every cross-block bilinear form. -/
theorem linear_expectation_independent_bilinear_sq_le {Ω Ψ ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (R : (Ψ → ℝ) →ₗ[ℝ] ℝ)
    (hLpos : ∀ F : Ω → ℝ, (∀ x, 0 ≤ F x) → 0 ≤ L F)
    (X : Ω → ι → Fin 3 → ℝ) (Y : Ψ → κ → Fin 3 → ℝ)
    (hX : ∀ U : ι → Fin 3 → ℝ,
      L (fun x => (∑ p : ι × Fin 3, U p.1 p.2 * X x p.1 p.2) ^ 2) ≤
        ∑ p : ι × Fin 3, U p.1 p.2 ^ 2)
    (hY : ∀ V : κ → Fin 3 → ℝ,
      R (fun y => (∑ p : κ × Fin 3, V p.1 p.2 * Y y p.1 p.2) ^ 2) ≤
        ∑ p : κ × Fin 3, V p.1 p.2 ^ 2)
    (M : ι → κ → ℝ) :
    L (fun x => R (fun y =>
      (∑ p : ι × κ, M p.1 p.2 * ∑ a : Fin 3, X x p.1 a * Y y p.2 a) ^ 2)) ≤
      3 * ∑ p : ι × κ, M p.1 p.2 ^ 2 := by
  have hpoint (x : Ω) :
      R (fun y =>
        (∑ p : ι × κ, M p.1 p.2 * ∑ a : Fin 3, X x p.1 a * Y y p.2 a) ^ 2) ≤
      ∑ q : κ × Fin 3, (∑ i : ι, M i q.1 * X x i q.2) ^ 2 := by
    have h := hY (fun j a => ∑ i : ι, M i j * X x i a)
    simpa only [finite_bilinear_as_linear] using h
  calc
    _ ≤ L (fun x => ∑ q : κ × Fin 3, (∑ i : ι, M i q.1 * X x i q.2) ^ 2) :=
      linear_expectation_mono L hLpos _ _ hpoint
    _ = ∑ q : κ × Fin 3, L (fun x => (∑ i : ι, M i q.1 * X x i q.2) ^ 2) :=
      linear_expectation_sum L _
    _ ≤ ∑ q : κ × Fin 3, ∑ i : ι, M i q.1 ^ 2 :=
      Finset.sum_le_sum (fun q _ => linear_expectation_coordinate_linear_sq_le L X hX (fun i => M i q.1) q.2)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
      norm_num only [Nat.cast_ofNat]

/-- A centered vector has zero expectation against every fixed linear combination. -/
theorem linear_expectation_linear_eq_zero {Ω ι : Type*} [Fintype ι]
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Ω → ι → Fin 3 → ℝ)
    (hX : ∀ i a, E (fun x => X x i a) = 0) (U : ι → Fin 3 → ℝ) :
    E (fun x => ∑ p : ι × Fin 3, U p.1 p.2 * X x p.1 p.2) = 0 := by
  simp_rw [linear_expectation_sum, linear_expectation_const_mul, hX, mul_zero]
  exact Finset.sum_const_zero

/-- Splitting the time indices splits every linear expression. -/
theorem finite_sum_vector_linear_split {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : (ι ⊕ κ) → Fin 3 → ℝ) (X : ι → Fin 3 → ℝ) (Y : κ → Fin 3 → ℝ) :
    (∑ p : (ι ⊕ κ) × Fin 3, U p.1 p.2 * Sum.elim X Y p.1 p.2) =
      (∑ p : ι × Fin 3, U (.inl p.1) p.2 * X p.1 p.2) +
        ∑ p : κ × Fin 3, U (.inr p.1) p.2 * Y p.1 p.2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- Joining independent centered vectors preserves a linear second-moment bound with constant one. -/
theorem linear_expectation_independent_linear_sq_le {Ω Ψ ι κ : Type*}
    [Fintype Ω] [Fintype Ψ] [Fintype ι] [Fintype κ]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (R : (Ψ → ℝ) →ₗ[ℝ] ℝ)
    (hL : L (fun _ => 1) = 1) (hR : R (fun _ => 1) = 1)
    (X : Ω → ι → Fin 3 → ℝ) (Y : Ψ → κ → Fin 3 → ℝ)
    (hY0 : ∀ j a, R (fun y => Y y j a) = 0)
    (hX : ∀ U : ι → Fin 3 → ℝ,
      L (fun x => (∑ p : ι × Fin 3, U p.1 p.2 * X x p.1 p.2) ^ 2) ≤
        ∑ p : ι × Fin 3, U p.1 p.2 ^ 2)
    (hY : ∀ V : κ → Fin 3 → ℝ,
      R (fun y => (∑ p : κ × Fin 3, V p.1 p.2 * Y y p.1 p.2) ^ 2) ≤
        ∑ p : κ × Fin 3, V p.1 p.2 ^ 2)
    (U : (ι ⊕ κ) → Fin 3 → ℝ) :
    L (fun x => R (fun y =>
      (∑ p : (ι ⊕ κ) × Fin 3, U p.1 p.2 * Sum.elim (X x) (Y y) p.1 p.2) ^ 2)) ≤
      ∑ p : (ι ⊕ κ) × Fin 3, U p.1 p.2 ^ 2 := by
  let F (x : Ω) := ∑ p : ι × Fin 3, U (.inl p.1) p.2 * X x p.1 p.2
  let G (y : Ψ) := ∑ p : κ × Fin 3, U (.inr p.1) p.2 * Y y p.1 p.2
  have hG : R G = 0 := by
    exact linear_expectation_linear_eq_zero R Y hY0 (fun j a => U (.inr j) a)
  have hsq := linear_expectation_independent_square_add L R hL hR F G (fun _ _ => 0)
    hG (fun _ => map_zero R) (fun _ => map_zero L)
  simp only [mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    linear_expectation_const R hR, linear_expectation_const L hL] at hsq
  simp_rw [finite_sum_vector_linear_split]
  change L (fun x => R (fun y => (F x + G y) ^ 2)) ≤ _
  rw [hsq]
  have hb := add_le_add (hX (fun i a => U (.inl i) a)) (hY (fun j a => U (.inr j) a))
  simpa only [F, G, Fintype.sum_prod_type, Fintype.sum_sum_type] using hb


/-- An exact resampling identity for complementary sets of independent coordinates. -/
theorem finite_coordinate_mixing_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : ι → Prop) [DecidablePred P] (p q F : (ι → α) → ℝ)
    (hp : ∀ s t : ι → α, p (fun i => if P i then s i else t i) = p s)
    (hq : ∀ s t : ι → α, q (fun i => if P i then s i else t i) = q t) :
    (∑ s : ι → α, ∑ t : ι → α, p s * q t * F (fun i => if P i then s i else t i)) =
      (Fintype.card (ι → α) : ℝ) * ∑ s : ι → α, p s * q s * F s := by
  let e : ((ι → α) × (ι → α)) ≃ ((ι → α) × (ι → α)) :=
    { toFun z := ((fun i => if P i then z.1 i else z.2 i),
        (fun i => if P i then z.2 i else z.1 i))
      invFun z := ((fun i => if P i then z.1 i else z.2 i),
        (fun i => if P i then z.2 i else z.1 i))
      left_inv z := by
        apply Prod.ext <;> funext i <;> dsimp only
        · by_cases h : P i <;> simp only [h, ite_true, ite_false]
        · by_cases h : P i <;> simp only [h, ite_true, ite_false]
      right_inv z := by
        apply Prod.ext <;> funext i <;> dsimp only
        · by_cases h : P i <;> simp only [h, ite_true, ite_false]
        · by_cases h : P i <;> simp only [h, ite_true, ite_false] }
  let H (z : (ι → α) × (ι → α)) : ℝ := p z.1 * q z.1 * F z.1
  calc
    _ = ∑ z : (ι → α) × (ι → α), H (e z) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      dsimp only [H, e, Equiv.coe_fn_mk]
      rw [hp, hq]
    _ = ∑ z : (ι → α) × (ι → α), H z := Equiv.sum_comp e H
    _ = _ := by
      rw [Fintype.sum_prod_type]
      dsimp only [H]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.mul_sum]


/-- The position at a time is determined by the steps strictly before that time. -/
theorem walk_position_at_congr_prefix {d N : ℕ} (hd : 0 < d)
    (s t : WalkSteps d N) (M k : ℕ) (hk : k ≤ N) (hkM : k ≤ M)
    (hst : ∀ i : Fin N, i.val < M → s i = t i) :
    walkPositionAt hd s k hk = walkPositionAt hd t k hk := by
  ext a
  unfold walkPositionAt
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < k
  · rw [hst i (hi.trans_le hkM)]
  · simp only [hi, false_and, ite_false]

/-- A displacement over a time interval is the sum of precisely the steps in that interval. -/
theorem walk_position_at_increment_sum {d N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    walkPositionAt hd s b hb - walkPositionAt hd s a (hab.trans hb) =
      ∑ i : Fin N, if a ≤ i.val ∧ i.val < b then stepDisplacement (s i) else 0 := by
  ext c
  simp only [Pi.sub_apply, walkPositionAt, Finset.sum_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hia : i.val < a
  · have hib : i.val < b := hia.trans_le hab
    have han : ¬ a ≤ i.val := Nat.not_le.mpr hia
    simp only [hia, hib, true_and, han, false_and, ite_false, Pi.zero_apply, sub_self]
  · have hai : a ≤ i.val := Nat.le_of_not_gt hia
    by_cases hib : i.val < b
    · simp only [hia, hib, false_and, true_and, hai, ite_true, ite_false, sub_zero,
        stepDisplacement, Pi.single_apply]
      by_cases hc : (s i).1 = c
      · simp only [hc, ite_true]
      · simp only [hc, Ne.symm hc, ite_false]
    · simp only [hia, hib, false_and, and_false, ite_false, Pi.zero_apply, sub_self]

/-- Equal prefix steps give equal actual modified masses when all selected times lie in that prefix. -/
theorem tilted_mass_congr_prefix {d N : ℕ} (hd : 0 < d)
    (a : Fin (N + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (M : ℕ) (haM : a.val ≤ M)
    (hAM : ∀ k ∈ A, k.val ≤ M) (s t : WalkSteps d N)
    (hst : ∀ i : Fin N, i.val < M → s i = t i) :
    walkPinningTiltedWalkMass hd a A hA s = walkPinningTiltedWalkMass hd a A hA t := by
  unfold walkPinningTiltedWalkMass
  dsimp only
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have hp : (max a (walkPinningPreviousMarkedTime A k)).val ≤ M := by
    rw [Fin.val_max]
    exact max_le haM ((walkPinningPreviousMarkedTime_lt A k).le.trans (hAM k hk))
  rw [walk_position_at_congr_prefix hd s t M k.val _ (hAM k hk) hst,
    walk_position_at_congr_prefix hd s t M (max a (walkPinningPreviousMarkedTime A k)).val _ hp hst]

/-- The mass of a single selected interval depends only on the steps after its base. -/
theorem tilted_mass_singleton_congr_suffix {d N : ℕ} (hd : 0 < d)
    (a : Fin (N + 1)) (k : ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), a.val < j.val)
    (s t : WalkSteps d N) (hst : ∀ i : Fin N, a.val ≤ i.val → s i = t i) :
    walkPinningTiltedWalkMass hd a {k} hA s = walkPinningTiltedWalkMass hd a {k} hA t := by
  rw [tilted_mass_singleton, tilted_mass_singleton]
  have hak : a.val ≤ k.val := (hA k (Finset.mem_singleton_self k)).le
  have hinc :
      walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
        walkPositionAt hd s a.val (Nat.le_of_lt_succ a.isLt) =
      walkPositionAt hd t k.val (Finset.mem_Icc.mp k.property).2 -
        walkPositionAt hd t a.val (Nat.le_of_lt_succ a.isLt) := by
    rw [walk_position_at_increment_sum hd s a.val k.val hak,
      walk_position_at_increment_sum hd t a.val k.val hak]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : a.val ≤ i.val ∧ i.val < k.val
    · rw [ite_eq_left hi, ite_eq_left hi, hst i hi.1]
    · rw [ite_eq_right hi, ite_eq_right hi]
  rw [hinc]

/-- The real cardinal of all length-N simple-walk step strings is the normalizing factor. -/
theorem walk_steps_card_real (d N : ℕ) :
    (Fintype.card (WalkSteps d N) : ℝ) = (2 * (d : ℝ)) ^ N := by
  simp only [WalkSteps, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_comm (d : ℝ) 2]

/-- The actual law obtained by inserting the last meeting is a complementary-coordinate resampling. -/
theorem tilted_expectation_insert_resampling {d N : ℕ} (hd : 0 < d)
    (a : Fin (N + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (k : ↥(Finset.Icc (1 : ℕ) N)) (hmax : ∀ j ∈ A, j.val < k.val)
    (hA : ∀ j ∈ insert k A, a.val < j.val) (F : WalkSteps d N → ℝ) :
    let M := max a (walkPinningPreviousMarkedTime A k)
    let hA' : ∀ j ∈ A, a.val < j.val := fun j hj => hA j (Finset.mem_insert_of_mem hj)
    let hk : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), M.val < j.val := by
      intro j hj
      have hjk : j = k := Finset.mem_singleton.mp hj
      subst j
      exact max_lt (hA k (Finset.mem_insert_self k A)) (walkPinningPreviousMarkedTime_lt A k)
    walkPinningTiltedExpectation hd a (insert k A) hA F =
      walkPinningTiltedExpectation hd a A hA' (fun s =>
        walkPinningTiltedExpectation hd M {k} hk
          (fun t => F (fun i => if i.val < M.val then s i else t i))) := by
  dsimp only
  let M := max a (walkPinningPreviousMarkedTime A k)
  let hA' : ∀ j ∈ A, a.val < j.val := fun j hj => hA j (Finset.mem_insert_of_mem hj)
  have hkM : M.val < k.val := max_lt (hA k (Finset.mem_insert_self k A))
    (walkPinningPreviousMarkedTime_lt A k)
  let hk : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), M.val < j.val := by
    intro j hj
    have hjk : j = k := Finset.mem_singleton.mp hj
    subst j
    exact hkM
  let p := walkPinningTiltedWalkMass hd a A hA'
  let q := walkPinningTiltedWalkMass hd M {k} hk
  have hAM : ∀ j ∈ A, j.val ≤ M.val := by
    intro j hj
    have hp : j.val ≤ (walkPinningPreviousMarkedTime A k).val := by
      change j.val ≤ (A.filter (fun t => t.val < k.val)).sup (fun t => t.val)
      exact Finset.le_sup (s := A.filter (fun t => t.val < k.val)) (f := fun t => t.val) (Finset.mem_filter.mpr ⟨hj, hmax j hj⟩)
    exact hp.trans (by change _ ≤ max a.val (walkPinningPreviousMarkedTime A k).val; exact Nat.le_max_right _ _)
  have hp (s t : WalkSteps d N) : p (fun i => if i.val < M.val then s i else t i) = p s := by
    apply tilted_mass_congr_prefix hd a A hA' M.val (by change a.val ≤ max a.val (walkPinningPreviousMarkedTime A k).val; exact Nat.le_max_left _ _) hAM
    intro i hi
    exact ite_eq_left hi
  have hq (s t : WalkSteps d N) : q (fun i => if i.val < M.val then s i else t i) = q t := by
    apply tilted_mass_singleton_congr_suffix
    intro i hi
    exact ite_eq_right (Nat.not_lt.mpr hi)
  have hpoint (s : WalkSteps d N) :
      walkPinningTiltedWalkMass hd a (insert k A) hA s =
      (Fintype.card (WalkSteps d N) : ℝ) * (p s * q s) := by
    rw [tilted_mass_insert_largest hd a A k hmax hA, walk_steps_card_real]
    dsimp only [p, q]
    rw [tilted_mass_singleton]
    have hn : (2 * (d : ℝ)) ^ N ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) (by exact_mod_cast hd.ne'))
    field_simp
    dsimp only [M]
    ring
  have hmix := finite_coordinate_mixing_sum (fun i : Fin N => i.val < M.val) p q F hp hq
  unfold walkPinningTiltedExpectation
  change (∑ s, walkPinningTiltedWalkMass hd a (insert k A) hA s * F s) =
    ∑ s, p s * ∑ t, q t * F (fun i => if i.val < M.val then s i else t i)
  calc
    _ = (Fintype.card (WalkSteps d N) : ℝ) * ∑ s, p s * q s * F s := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [hpoint]
      ring
    _ = ∑ s, ∑ t, p s * q t * F (fun i => if i.val < M.val then s i else t i) := hmix.symm
    _ = _ := by
      simp only [Finset.mul_sum, mul_assoc]


/-- A matrix sum over two disjoint index sets separates into its four rectangles. -/
theorem finite_sum_sum_matrix_split {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : (ι ⊕ κ) → (ι ⊕ κ) → ℝ) :
    (∑ p : (ι ⊕ κ) × (ι ⊕ κ), F p.1 p.2) =
      (∑ p : ι × ι, F (.inl p.1) (.inl p.2)) +
      (∑ p : κ × κ, F (.inr p.1) (.inr p.2)) +
      (∑ p : ι × κ, F (.inl p.1) (.inr p.2)) +
      (∑ p : ι × κ, F (.inr p.2) (.inl p.1)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j : κ => fun i : ι => F (.inr j) (.inl i))]
  ring

/-- A symmetric quadratic expression splits into two internal expressions and twice their cross term. -/
theorem finite_sum_vector_quadratic_split {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : (ι ⊕ κ) → (ι ⊕ κ) → ℝ) (hM : ∀ i j, M i j = M j i)
    (X : ι → Fin 3 → ℝ) (Y : κ → Fin 3 → ℝ) :
    (∑ p : (ι ⊕ κ) × (ι ⊕ κ),
      M p.1 p.2 * ∑ a : Fin 3, Sum.elim X Y p.1 a * Sum.elim X Y p.2 a) =
      (∑ p : ι × ι, M (.inl p.1) (.inl p.2) * ∑ a : Fin 3, X p.1 a * X p.2 a) +
      (∑ p : κ × κ, M (.inr p.1) (.inr p.2) * ∑ a : Fin 3, Y p.1 a * Y p.2 a) +
      2 * ∑ p : ι × κ, M (.inl p.1) (.inr p.2) * ∑ a : Fin 3, X p.1 a * Y p.2 a := by
  rw [finite_sum_sum_matrix_split (fun i j =>
    M i j * ∑ a : Fin 3, Sum.elim X Y i a * Sum.elim X Y j a)]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hcross :
      (∑ p : ι × κ, M (.inr p.2) (.inl p.1) * ∑ a : Fin 3, Y p.2 a * X p.1 a) =
      ∑ p : ι × κ, M (.inl p.1) (.inr p.2) * ∑ a : Fin 3, X p.1 a * Y p.2 a := by
    apply Finset.sum_congr rfl
    intro p _
    rw [hM (.inr p.2) (.inl p.1)]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    exact mul_comm _ _
  rw [hcross]
  ring

/-- The matrix square sum splits with the same factor of two on its cross rectangle. -/
theorem finite_sum_matrix_square_split {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : (ι ⊕ κ) → (ι ⊕ κ) → ℝ) (hM : ∀ i j, M i j = M j i) :
    (∑ p : (ι ⊕ κ) × (ι ⊕ κ), M p.1 p.2 ^ 2) =
      (∑ p : ι × ι, M (.inl p.1) (.inl p.2) ^ 2) +
      (∑ p : κ × κ, M (.inr p.1) (.inr p.2) ^ 2) +
      2 * ∑ p : ι × κ, M (.inl p.1) (.inr p.2) ^ 2 := by
  rw [finite_sum_sum_matrix_split (fun i j => M i j ^ 2)]
  have hcross : (∑ p : ι × κ, M (.inr p.2) (.inl p.1) ^ 2) =
      ∑ p : ι × κ, M (.inl p.1) (.inr p.2) ^ 2 := by
    apply Finset.sum_congr rfl
    intro p _
    rw [hM (.inr p.2) (.inl p.1)]
  rw [hcross]
  ring


/-- The finite algebra for joining two independent vector families. The two internal variance estimates are explicit inputs to this ordinary assembly lemma. -/
theorem independent_quadratic_variance_assembly {Ω Ψ ι κ : Type*}
    [Fintype Ω] [Fintype Ψ] [Fintype ι] [Fintype κ]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (R : (Ψ → ℝ) →ₗ[ℝ] ℝ)
    (hL : L (fun _ => 1) = 1) (hR : R (fun _ => 1) = 1)
    (hLpos : ∀ F : Ω → ℝ, (∀ x, 0 ≤ F x) → 0 ≤ L F)
    (X : Ω → ι → Fin 3 → ℝ) (Y : Ψ → κ → Fin 3 → ℝ)
    (hX0 : ∀ i a, L (fun x => X x i a) = 0)
    (hY0 : ∀ j a, R (fun y => Y y j a) = 0)
    (hX : ∀ U : ι → Fin 3 → ℝ,
      L (fun x => (∑ p : ι × Fin 3, U p.1 p.2 * X x p.1 p.2) ^ 2) ≤
        ∑ p : ι × Fin 3, U p.1 p.2 ^ 2)
    (hY : ∀ V : κ → Fin 3 → ℝ,
      R (fun y => (∑ p : κ × Fin 3, V p.1 p.2 * Y y p.1 p.2) ^ 2) ≤
        ∑ p : κ × Fin 3, V p.1 p.2 ^ 2)
    (M : (ι ⊕ κ) → (ι ⊕ κ) → ℝ) (hM : ∀ i j, M i j = M j i)
    (hQX :
      let Q : Ω → ℝ := fun x => ∑ p : ι × ι,
        M (.inl p.1) (.inl p.2) * ∑ a : Fin 3, X x p.1 a * X x p.2 a;
      L (fun x => (Q x - L Q) ^ 2) ≤ 18 * ∑ p : ι × ι, M (.inl p.1) (.inl p.2) ^ 2)
    (hQY :
      let Q : Ψ → ℝ := fun y => ∑ p : κ × κ,
        M (.inr p.1) (.inr p.2) * ∑ a : Fin 3, Y y p.1 a * Y y p.2 a;
      R (fun y => (Q y - R Q) ^ 2) ≤ 18 * ∑ p : κ × κ, M (.inr p.1) (.inr p.2) ^ 2) :
    let Q : Ω → Ψ → ℝ := fun x y => ∑ p : (ι ⊕ κ) × (ι ⊕ κ),
      M p.1 p.2 * ∑ a : Fin 3, Sum.elim (X x) (Y y) p.1 a * Sum.elim (X x) (Y y) p.2 a
    let E : (Ω → Ψ → ℝ) → ℝ := fun F => L (fun x => R (F x))
    E (fun x y => (Q x y - E Q) ^ 2) ≤
      18 * ∑ p : (ι ⊕ κ) × (ι ⊕ κ), M p.1 p.2 ^ 2 := by
  let QX (x : Ω) : ℝ := ∑ p : ι × ι,
    M (.inl p.1) (.inl p.2) * ∑ a : Fin 3, X x p.1 a * X x p.2 a
  let QY (y : Ψ) : ℝ := ∑ p : κ × κ,
    M (.inr p.1) (.inr p.2) * ∑ a : Fin 3, Y y p.1 a * Y y p.2 a
  let B (x : Ω) (y : Ψ) : ℝ := ∑ p : ι × κ,
    M (.inl p.1) (.inr p.2) * ∑ a : Fin 3, X x p.1 a * Y y p.2 a
  let Q (x : Ω) (y : Ψ) : ℝ := ∑ p : (ι ⊕ κ) × (ι ⊕ κ),
    M p.1 p.2 * ∑ a : Fin 3, Sum.elim (X x) (Y y) p.1 a * Sum.elim (X x) (Y y) p.2 a
  let E (F : Ω → Ψ → ℝ) : ℝ := L (fun x => R (F x))
  have hBx (x : Ω) : R (B x) = 0 := by
    have hz := linear_expectation_linear_eq_zero R Y hY0
      (fun j a => ∑ i : ι, M (.inl i) (.inr j) * X x i a)
    have heq : (fun y => ∑ p : κ × Fin 3,
        (∑ i : ι, M (.inl i) (.inr p.1) * X x i p.2) * Y y p.1 p.2) = B x := by
      funext y
      exact finite_bilinear_as_linear (fun i j => M (.inl i) (.inr j)) (X x) (Y y)
    rw [heq] at hz
    exact hz
  have hBy (y : Ψ) : L (fun x => B x y) = 0 := by
    have hp (x : Ω) : B x y = ∑ p : ι × κ, ∑ a : Fin 3,
        (M (.inl p.1) (.inr p.2) * Y y p.2 a) * X x p.1 a := by
      dsimp only [B]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro a _
      ring
    simp_rw [hp, linear_expectation_sum, linear_expectation_const_mul, hX0, mul_zero]
    simp only [Finset.sum_const_zero]
  have hsplit (x : Ω) (y : Ψ) : Q x y = QX x + QY y + 2 * B x y :=
    finite_sum_vector_quadratic_split M hM (X x) (Y y)
  have hEQ : E Q = L QX + R QY := by
    have hi (x : Ω) : R (fun y => Q x y) = QX x + R QY := by
      have hf : (fun y => Q x y) = (fun y => QX x + QY y + 2 * B x y) := funext (hsplit x)
      rw [hf, linear_expectation_add, linear_expectation_add,
        linear_expectation_const R hR, linear_expectation_const_mul]
      change QX x + R QY + 2 * R (B x) = _
      rw [hBx, mul_zero, add_zero]
    change L (fun x => R (fun y => Q x y)) = _
    simp_rw [hi, linear_expectation_add, linear_expectation_const L hL]

  have hG : R (fun y => QY y - R QY) = 0 := by
    rw [linear_expectation_sub, linear_expectation_const R hR, sub_self]
  have hcenter (x : Ω) (y : Ψ) :
      Q x y - E Q = (QX x - L QX) + (QY y - R QY) + 2 * B x y := by
    rw [hsplit, hEQ]
    ring
  have hsq := linear_expectation_independent_square_add L R hL hR
    (fun x => QX x - L QX) (fun y => QY y - R QY) B hG hBx hBy
  have hBbound := linear_expectation_independent_bilinear_sq_le L R hLpos X Y hX hY
    (fun i j => M (.inl i) (.inr j))
  change E (fun x y => (Q x y - E Q) ^ 2) ≤ _
  change L (fun x => R (fun y => (Q x y - E Q) ^ 2)) ≤ _
  simp_rw [hcenter]
  rw [hsq]
  have hbound := add_le_add (add_le_add hQX hQY)
    (mul_le_mul_of_nonneg_left hBbound (by norm_num : (0 : ℝ) ≤ 4))
  rw [finite_sum_matrix_square_split M hM]
  have hnonneg : 0 ≤ ∑ p : ι × κ, M (.inl p.1) (.inr p.2) ^ 2 :=
    Finset.sum_nonneg (fun p _ => sq_nonneg _)
  change L (fun x => (QX x - L QX) ^ 2) + R (fun y => (QY y - R QY) ^ 2) +
    4 * L (fun x => R (fun y => B x y ^ 2)) ≤ _ at hbound
  linarith only [hbound, hnonneg]


/-- A finite sum vanishes when a bijection negates its summand. -/
theorem finite_sum_eq_zero_of_sign_reversing_equiv {Ω : Type*} [Fintype Ω]
    (e : Ω ≃ Ω) (F : Ω → ℝ) (hF : ∀ x, F (e x) = -F x) :
    (∑ x, F x) = 0 := by
  have he := Equiv.sum_comp e F
  rw [Finset.sum_congr rfl (fun x _ => hF x), Finset.sum_neg_distrib] at he
  linarith only [he]

/-- A linear expression in one nearest-neighbor step selects precisely that step's axis. -/
theorem step_coordinate_linear_eq {d : ℕ} (U : Fin d → ℝ) (s : Fin d × Bool) :
    (∑ a : Fin d, U a * (stepDisplacement s a : ℝ)) =
      if s.2 then U s.1 else -U s.1 := by
  rw [Finset.sum_eq_single s.1]
  · simp only [stepDisplacement, Pi.single_eq_same]
    cases h : s.2 <;> norm_num [h]
  · intro a _ ha
    simp only [stepDisplacement, Pi.single_eq_of_ne ha, Int.cast_zero, mul_zero]
  · intro hs
    exact False.elim (hs (Finset.mem_univ _))

/-- Negating a step negates every linear expression in its coordinates. -/
theorem step_coordinate_linear_bool_not {d : ℕ} (U : Fin d → ℝ) (s : Fin d × Bool) :
    (∑ a : Fin d, U a * (stepDisplacement (s.1, !s.2) a : ℝ)) =
      -(∑ a : Fin d, U a * (stepDisplacement s a : ℝ)) := by
  simp_rw [stepDisplacement_bool_not, Int.cast_neg, mul_neg]
  rw [Finset.sum_neg_distrib]

/-- Coordinate means vanish under the ordinary uniform finite walk law. -/
theorem finite_walk_coordinate_sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (i : ι) (a : Fin d) :
    (∑ s : ι → Fin d × Bool, (stepDisplacement (s i) a : ℝ)) = 0 := by
  apply finite_sum_eq_zero_of_sign_reversing_equiv (flipStepCoordinate i)
  intro s
  rw [flipStepCoordinate_self, stepDisplacement_bool_not, Int.cast_neg]

/-- Linear expressions at distinct ordinary-walk times have zero cross moment. -/
theorem finite_walk_linear_cross_sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (U : ι → Fin d → ℝ) (i j : ι) (hij : i ≠ j) :
    (∑ s : ι → Fin d × Bool,
      (∑ a : Fin d, U i a * (stepDisplacement (s i) a : ℝ)) *
        (∑ a : Fin d, U j a * (stepDisplacement (s j) a : ℝ))) = 0 := by
  apply finite_sum_eq_zero_of_sign_reversing_equiv (flipStepCoordinate i)
  intro s
  rw [flipStepCoordinate_self, flipStepCoordinate_ne i s (Ne.symm hij),
    step_coordinate_linear_bool_not, neg_mul]

/-- The ordinary finite walk has linear second-moment constant one, before normalization. -/
theorem finite_walk_linear_second_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (U : ι → Fin d → ℝ) :
    (∑ s : ι → Fin d × Bool,
      (∑ p : ι × Fin d, U p.1 p.2 * (stepDisplacement (s p.1) p.2 : ℝ)) ^ 2) ≤
      (Fintype.card (ι → Fin d × Bool) : ℝ) * ∑ p : ι × Fin d, U p.1 p.2 ^ 2 := by
  let T (i : ι) (s : ι → Fin d × Bool) : ℝ :=
    ∑ a : Fin d, U i a * (stepDisplacement (s i) a : ℝ)
  have hcross (i j : ι) (hij : i ≠ j) : (∑ s, T i s * T j s) = 0 :=
    finite_walk_linear_cross_sum_eq_zero U i j hij
  have hdiag (i : ι) : (∑ s, (T i s) ^ 2) ≤
      (Fintype.card (ι → Fin d × Bool) : ℝ) * ∑ a : Fin d, U i a ^ 2 := by
    calc
      _ ≤ ∑ _s : ι → Fin d × Bool, ∑ a : Fin d, U i a ^ 2 := by
        apply Finset.sum_le_sum
        intro s _
        dsimp only [T]
        rw [step_coordinate_linear_eq]
        have hp : (if (s i).2 then U i (s i).1 else -U i (s i).1) ^ 2 = U i (s i).1 ^ 2 := by
          split_ifs
          · rfl
          · exact neg_sq _
        rw [hp]
        exact Finset.single_le_sum (fun a _ => sq_nonneg (U i a)) (Finset.mem_univ _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum : (∑ s, (∑ i : ι, T i s) ^ 2) = ∑ i : ι, ∑ s, T i s ^ 2 := by
    have hx (s : ι → Fin d × Bool) : (∑ i : ι, T i s) ^ 2 =
        ∑ i : ι, ∑ j : ι, T i s * T j s := by
      rw [pow_two, Fintype.sum_mul_sum]
    simp_rw [hx]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · apply Finset.sum_congr rfl
      intro s _
      exact (pow_two _).symm
    · intro j _ hji
      exact hcross i j (Ne.symm hji)
    · intro hi
      exact False.elim (hi (Finset.mem_univ _))
  simp only [Fintype.sum_prod_type]
  change (∑ s, (∑ i : ι, T i s) ^ 2) ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ i : ι, (Fintype.card (ι → Fin d × Bool) : ℝ) * ∑ a : Fin d, U i a ^ 2 :=
      Finset.sum_le_sum (fun i _ => hdiag i)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The actual empty-mark law retains the zero coordinate means of the ordinary walk. -/
theorem tilted_expectation_empty_coordinate_eq_zero {d N : ℕ} (hd : 0 < d)
    (a : Fin (N + 1)) (hA : ∀ k ∈ (∅ : Finset ↥(Finset.Icc (1 : ℕ) N)), a.val < k.val)
    (i : Fin N) (c : Fin d) :
    walkPinningTiltedExpectation hd a ∅ hA (fun s => (stepDisplacement (s i) c : ℝ)) = 0 := by
  unfold walkPinningTiltedExpectation walkPinningTiltedWalkMass
  dsimp only
  simp only [Finset.prod_empty, one_div_mul_eq_div, ← Finset.sum_div,
    finite_walk_coordinate_sum_eq_zero, zero_div]

/-- The actual empty-mark law has linear second-moment constant one. -/
theorem tilted_expectation_empty_linear_sq_le {d N : ℕ} (hd : 0 < d)
    (a : Fin (N + 1)) (hA : ∀ k ∈ (∅ : Finset ↥(Finset.Icc (1 : ℕ) N)), a.val < k.val)
    (U : Fin N → Fin d → ℝ) :
    walkPinningTiltedExpectation hd a ∅ hA (fun s =>
      (∑ p : Fin N × Fin d, U p.1 p.2 * (stepDisplacement (s p.1) p.2 : ℝ)) ^ 2) ≤
      ∑ p : Fin N × Fin d, U p.1 p.2 ^ 2 := by
  have hD : 0 < (2 * (d : ℝ)) ^ N := pow_pos (mul_pos (by norm_num) (by exact_mod_cast hd)) N
  unfold walkPinningTiltedExpectation walkPinningTiltedWalkMass
  dsimp only
  simp only [Finset.prod_empty, one_div_mul_eq_div, ← Finset.sum_div]
  apply (div_le_iff₀ hD).mpr
  have h := finite_walk_linear_second_moment_le U
  rw [walk_steps_card_real] at h
  simpa only [mul_comm] using h

/-- The ordinary walk quadratic variance has a stronger bound than the constant used for joining intervals. -/
theorem tilted_expectation_empty_quadratic_variance_le {d N : ℕ} (hd : 0 < d)
    (a : Fin (N + 1)) (hA : ∀ k ∈ (∅ : Finset ↥(Finset.Icc (1 : ℕ) N)), a.val < k.val)
    (M : Fin N → Fin N → ℝ) (hM0 : ∀ i, M i i = 0) (hM : ∀ i j, M i j = M j i) :
    let E := walkPinningTiltedExpectation hd a ∅ hA
    let Q : WalkSteps d N → ℝ := fun s =>
      ∑ p : Fin N × Fin N, M p.1 p.2 * realStepDot (s p.1) (s p.2)
    E (fun s => (Q s - E Q) ^ 2) ≤ 18 * ∑ p : Fin N × Fin N, M p.1 p.2 ^ 2 := by
  dsimp only
  rw [tilted_expectation_centered_square]
  have hD : 0 < (2 * (d : ℝ)) ^ N := pow_pos (mul_pos (by norm_num) (by exact_mod_cast hd)) N
  have hsecond : walkPinningTiltedExpectation hd a ∅ hA
      (fun s => (∑ p : Fin N × Fin N, M p.1 p.2 * realStepDot (s p.1) (s p.2)) ^ 2) ≤
      2 * ∑ p : Fin N × Fin N, M p.1 p.2 ^ 2 := by
    unfold walkPinningTiltedExpectation walkPinningTiltedWalkMass
    dsimp only
    simp only [Finset.prod_empty, one_div_mul_eq_div, ← Finset.sum_div]
    apply (div_le_iff₀ hD).mpr
    have h := finite_step_quadratic_second_moment_le (d := d) M hM0 hM
    rw [walk_steps_card_real] at h
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  have hsum : 0 ≤ ∑ p : Fin N × Fin N, M p.1 p.2 ^ 2 := Finset.sum_nonneg (fun p _ => sq_nonneg _)
  exact (sub_le_self _ (sq_nonneg _)).trans (hsecond.trans (by linarith only [hsum]))


/-- A finite sum over a concatenated walk is the corresponding sum over its two pieces. -/
theorem sum_walk_append (d a b : ℕ) (F : WalkSteps d (a + b) → ℝ) :
    (∑ s, F s) = ∑ u : WalkSteps d a, ∑ v : WalkSteps d b, F (Fin.append u v) := by
  let e : WalkSteps d a × WalkSteps d b ≃ WalkSteps d (a + b) := Fin.appendEquiv a b
  calc
    _ = ∑ p : WalkSteps d a × WalkSteps d b, F (e p) := (Equiv.sum_comp e F).symm
    _ = _ := Fintype.sum_prod_type _

/-- Under one selected meeting the preceding and following free pieces separate from the modified interval. -/
theorem tilted_mass_singleton_three_blocks {d : ℕ} (hd : 0 < d)
    (a r t : ℕ) (hr : 0 < r) (u : WalkSteps d a) (v : WalkSteps d r) (w : WalkSteps d t) :
    let N := a + (r + t)
    let k : ↥(Finset.Icc (1 : ℕ) N) := ⟨a + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let base : Fin (N + 1) := ⟨a, by omega⟩
    let hK : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), base.val < j.val := by
      intro j hj
      have he := Finset.mem_singleton.mp hj
      subst j
      exact Nat.lt_add_of_pos_right hr
    let l : ↥(Finset.Icc (1 : ℕ) r) := ⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩
    let hR : ∀ j ∈ ({l} : Finset ↥(Finset.Icc (1 : ℕ) r)), (0 : Fin (r + 1)).val < j.val := by
      intro j hj
      have he := Finset.mem_singleton.mp hj
      subst j
      exact hr
    walkPinningTiltedWalkMass hd base {k} hK (Fin.append u (Fin.append v w)) =
      (1 / (2 * (d : ℝ)) ^ a) *
        walkPinningTiltedWalkMass hd (0 : Fin (r + 1)) {l} hR v *
          (1 / (2 * (d : ℝ)) ^ t) := by
  dsimp only
  rw [tilted_mass_singleton, tilted_mass_singleton]
  simp only [Fin.val_mk, Fin.val_zero, Nat.add_sub_cancel_left, Nat.sub_zero]
  rw [walkPositionAt_append_right hd u (Fin.append v w) r (by omega),
    walkPositionAt_append_left hd v w r le_rfl,
    walkPositionAt_append_left hd u (Fin.append v w) a le_rfl]
  rw [walkPositionAt_zero_time]
  simp only [add_sub_cancel_left, sub_zero]
  rw [pow_add, pow_add]
  ring

/-- A literal product density on three concatenated finite walks gives the corresponding iterated expectation. -/
theorem finite_walk_weighted_three_blocks (d a r t : ℕ)
    (p : WalkSteps d (a + (r + t)) → ℝ) (pA : WalkSteps d a → ℝ)
    (pR : WalkSteps d r → ℝ) (pT : WalkSteps d t → ℝ)
    (hp : ∀ (u : WalkSteps d a) (v : WalkSteps d r) (w : WalkSteps d t),
      p (Fin.append u (Fin.append v w)) = pA u * pR v * pT w)
    (F : WalkSteps d (a + (r + t)) → ℝ) :
    (∑ s, p s * F s) = ∑ u, pA u * ∑ v, pR v * ∑ w, pT w * F (Fin.append u (Fin.append v w)) := by
  rw [sum_walk_append d a (r + t) (fun s => p s * F s)]
  have hi (u : WalkSteps d a) :
      (∑ z : WalkSteps d (r + t), p (Fin.append u z) * F (Fin.append u z)) =
      ∑ v : WalkSteps d r, ∑ w : WalkSteps d t,
        p (Fin.append u (Fin.append v w)) * F (Fin.append u (Fin.append v w)) :=
    sum_walk_append d r t _
  simp_rw [hi, hp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- The actual empty-mark expectation is precisely the ordinary uniform path average. -/
theorem tilted_expectation_empty_eq_average {d N : ℕ} (hd : 0 < d)
    (a : Fin (N + 1)) (hA : ∀ k ∈ (∅ : Finset ↥(Finset.Icc (1 : ℕ) N)), a.val < k.val)
    (F : WalkSteps d N → ℝ) :
    walkPinningTiltedExpectation hd a ∅ hA F = (∑ s, F s) / (2 * (d : ℝ)) ^ N := by
  unfold walkPinningTiltedExpectation walkPinningTiltedWalkMass
  dsimp only
  simp only [Finset.prod_empty, one_div_mul_eq_div, Finset.sum_div]

/-- The actual one-meeting expectation separates into its short modified interval and two ordinary uniform pieces. -/
theorem tilted_expectation_singleton_three_blocks {d : ℕ} (hd : 0 < d)
    (a r t : ℕ) (hr : 0 < r) (F : WalkSteps d (a + (r + t)) → ℝ) :
    let N := a + (r + t)
    let k : ↥(Finset.Icc (1 : ℕ) N) := ⟨a + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let base : Fin (N + 1) := ⟨a, by omega⟩
    let hK : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), base.val < j.val := by
      intro j hj
      have he := Finset.mem_singleton.mp hj
      subst j
      exact Nat.lt_add_of_pos_right hr
    let l : ↥(Finset.Icc (1 : ℕ) r) := ⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩
    let hR : ∀ j ∈ ({l} : Finset ↥(Finset.Icc (1 : ℕ) r)), (0 : Fin (r + 1)).val < j.val := by
      intro j hj
      have he := Finset.mem_singleton.mp hj
      subst j
      exact hr
    walkPinningTiltedExpectation hd base {k} hK F =
      (∑ u : WalkSteps d a,
        walkPinningTiltedExpectation hd (0 : Fin (r + 1)) {l} hR
          (fun v => (∑ w : WalkSteps d t, F (Fin.append u (Fin.append v w))) /
            (2 * (d : ℝ)) ^ t)) / (2 * (d : ℝ)) ^ a := by
  dsimp only
  unfold walkPinningTiltedExpectation
  rw [finite_walk_weighted_three_blocks d a r t _ (fun _ => 1 / (2 * (d : ℝ)) ^ a)
    (walkPinningTiltedWalkMass hd (0 : Fin (r + 1))
      {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
      (by intro j hj; have he := Finset.mem_singleton.mp hj; subst j; exact hr))
    (fun _ => 1 / (2 * (d : ℝ)) ^ t)
    (fun u v w => tilted_mass_singleton_three_blocks hd a r t hr u v w) F]
  simp only [one_div_mul_eq_div, ← Finset.sum_div]

/-- Joining independent vector families preserves their three explicit moment properties. This is ordinary conditional algebra, not a polymer theorem. -/
theorem independent_joined_vector_moments {Ω Ψ ι κ : Type*}
    [Fintype Ω] [Fintype Ψ] [Fintype ι] [Fintype κ]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (R : (Ψ → ℝ) →ₗ[ℝ] ℝ)
    (hL : L (fun _ => 1) = 1) (hR : R (fun _ => 1) = 1)
    (hLpos : ∀ F : Ω → ℝ, (∀ x, 0 ≤ F x) → 0 ≤ L F)
    (X : Ω → ι → Fin 3 → ℝ) (Y : Ψ → κ → Fin 3 → ℝ)
    (hX0 : ∀ i a, L (fun x => X x i a) = 0)
    (hY0 : ∀ j a, R (fun y => Y y j a) = 0)
    (hX1 : ∀ U : ι → Fin 3 → ℝ,
      L (fun x => (∑ p : ι × Fin 3, U p.1 p.2 * X x p.1 p.2) ^ 2) ≤
        ∑ p : ι × Fin 3, U p.1 p.2 ^ 2)
    (hY1 : ∀ U : κ → Fin 3 → ℝ,
      R (fun y => (∑ p : κ × Fin 3, U p.1 p.2 * Y y p.1 p.2) ^ 2) ≤
        ∑ p : κ × Fin 3, U p.1 p.2 ^ 2)
    (hX2 : ∀ (M : ι → ι → ℝ), (∀ i j, 0 ≤ M i j) → (∀ i, M i i = 0) →
      (∀ i j, M i j = M j i) →
      let Q : Ω → ℝ := fun x => ∑ p : ι × ι, M p.1 p.2 * ∑ a : Fin 3, X x p.1 a * X x p.2 a
      L (fun x => (Q x - L Q) ^ 2) ≤ 18 * ∑ p : ι × ι, M p.1 p.2 ^ 2)
    (hY2 : ∀ (M : κ → κ → ℝ), (∀ i j, 0 ≤ M i j) → (∀ i, M i i = 0) →
      (∀ i j, M i j = M j i) →
      let Q : Ψ → ℝ := fun y => ∑ p : κ × κ, M p.1 p.2 * ∑ a : Fin 3, Y y p.1 a * Y y p.2 a
      R (fun y => (Q y - R Q) ^ 2) ≤ 18 * ∑ p : κ × κ, M p.1 p.2 ^ 2) :
    let E : (Ω → Ψ → ℝ) → ℝ := fun F => L (fun x => R (F x))
    let Z : Ω → Ψ → (ι ⊕ κ) → Fin 3 → ℝ := fun x y => Sum.elim (X x) (Y y)
    (∀ i a, E (fun x y => Z x y i a) = 0) ∧
    (∀ U : (ι ⊕ κ) → Fin 3 → ℝ,
      E (fun x y => (∑ p : (ι ⊕ κ) × Fin 3, U p.1 p.2 * Z x y p.1 p.2) ^ 2) ≤
        ∑ p : (ι ⊕ κ) × Fin 3, U p.1 p.2 ^ 2) ∧
    (∀ (M : (ι ⊕ κ) → (ι ⊕ κ) → ℝ), (∀ i j, 0 ≤ M i j) → (∀ i, M i i = 0) →
      (∀ i j, M i j = M j i) →
      let Q : Ω → Ψ → ℝ := fun x y => ∑ p : (ι ⊕ κ) × (ι ⊕ κ),
        M p.1 p.2 * ∑ a : Fin 3, Z x y p.1 a * Z x y p.2 a
      E (fun x y => (Q x y - E Q) ^ 2) ≤ 18 * ∑ p : (ι ⊕ κ) × (ι ⊕ κ), M p.1 p.2 ^ 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i a
    cases i with
    | inl i =>
      change L (fun x => R (fun _ => X x i a)) = 0
      simp_rw [linear_expectation_const R hR]
      exact hX0 i a
    | inr j =>
      change L (fun _ => R (fun y => Y y j a)) = 0
      rw [hY0]
      exact linear_expectation_const L hL 0
  · intro U
    exact linear_expectation_independent_linear_sq_le L R hL hR X Y hY0 hX1 hY1 U
  · intro M hMn hMd hMs
    exact independent_quadratic_variance_assembly L R hL hR hLpos X Y hX0 hY0 hX1 hY1 M hMs
      (hX2 (fun i j => M (.inl i) (.inl j)) (fun i j => hMn _ _) (fun i => hMd _)
        (fun i j => hMs _ _))
      (hY2 (fun i j => M (.inr i) (.inr j)) (fun i j => hMn _ _) (fun i => hMd _)
        (fun i j => hMs _ _))

/-- A bijection of the coordinate indices preserves the three explicit vector moment properties. -/
theorem vector_moments_reindex {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Ω → ι → Fin 3 → ℝ) (e : ι ≃ κ)
    (h0 : ∀ i a, E (fun x => X x i a) = 0)
    (h1 : ∀ U : ι → Fin 3 → ℝ,
      E (fun x => (∑ p : ι × Fin 3, U p.1 p.2 * X x p.1 p.2) ^ 2) ≤
        ∑ p : ι × Fin 3, U p.1 p.2 ^ 2)
    (h2 : ∀ (M : ι → ι → ℝ), (∀ i j, 0 ≤ M i j) → (∀ i, M i i = 0) →
      (∀ i j, M i j = M j i) →
      let Q : Ω → ℝ := fun x => ∑ p : ι × ι, M p.1 p.2 * ∑ a : Fin 3, X x p.1 a * X x p.2 a
      E (fun x => (Q x - E Q) ^ 2) ≤ 18 * ∑ p : ι × ι, M p.1 p.2 ^ 2) :
    (∀ i a, E (fun x => X x (e.symm i) a) = 0) ∧
    (∀ U : κ → Fin 3 → ℝ,
      E (fun x => (∑ p : κ × Fin 3, U p.1 p.2 * X x (e.symm p.1) p.2) ^ 2) ≤
        ∑ p : κ × Fin 3, U p.1 p.2 ^ 2) ∧
    (∀ (M : κ → κ → ℝ), (∀ i j, 0 ≤ M i j) → (∀ i, M i i = 0) →
      (∀ i j, M i j = M j i) →
      let Q : Ω → ℝ := fun x => ∑ p : κ × κ, M p.1 p.2 *
        ∑ a : Fin 3, X x (e.symm p.1) a * X x (e.symm p.2) a
      E (fun x => (Q x - E Q) ^ 2) ≤ 18 * ∑ p : κ × κ, M p.1 p.2 ^ 2) := by
  refine ⟨fun i a => h0 (e.symm i) a, ?_, ?_⟩
  · intro U
    let V (i : ι) (a : Fin 3) : ℝ := U (e i) a
    have hp (x : Ω) :
        (∑ p : κ × Fin 3, U p.1 p.2 * X x (e.symm p.1) p.2) =
        ∑ p : ι × Fin 3, V p.1 p.2 * X x p.1 p.2 := by
      have he := Equiv.sum_comp (Equiv.prodCongr e (Equiv.refl (Fin 3)))
        (fun p : κ × Fin 3 => U p.1 p.2 * X x (e.symm p.1) p.2)
      simpa only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Equiv.symm_apply_apply] using he.symm
    have hn : (∑ p : ι × Fin 3, V p.1 p.2 ^ 2) = ∑ p : κ × Fin 3, U p.1 p.2 ^ 2 := by
      exact Equiv.sum_comp (Equiv.prodCongr e (Equiv.refl (Fin 3))) (fun p : κ × Fin 3 => U p.1 p.2 ^ 2)
    simpa only [hp, hn] using h1 V
  · intro M hMn hMd hMs
    let V (i j : ι) : ℝ := M (e i) (e j)
    let Q (x : Ω) : ℝ := ∑ p : κ × κ, M p.1 p.2 *
      ∑ a : Fin 3, X x (e.symm p.1) a * X x (e.symm p.2) a
    let QV (x : Ω) : ℝ := ∑ p : ι × ι, V p.1 p.2 * ∑ a : Fin 3, X x p.1 a * X x p.2 a
    have hQ : Q = QV := by
      funext x
      have he := Equiv.sum_comp (Equiv.prodCongr e e)
        (fun p : κ × κ => M p.1 p.2 * ∑ a : Fin 3, X x (e.symm p.1) a * X x (e.symm p.2) a)
      simpa only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.symm_apply_apply] using he.symm
    have hn : (∑ p : ι × ι, V p.1 p.2 ^ 2) = ∑ p : κ × κ, M p.1 p.2 ^ 2 :=
      Equiv.sum_comp (Equiv.prodCongr e e) (fun p : κ × κ => M p.1 p.2 ^ 2)
    have h := h2 V (fun i j => hMn _ _) (fun i => hMd _) (fun i j => hMs _ _)
    change E (fun x => (Q x - E Q) ^ 2) ≤ _
    rw [hQ]
    simpa only [hn] using h

/-- The three explicit coordinate moment properties for the actual ordinary walk law. -/
theorem tilted_expectation_empty_vector_moments (N : ℕ) :
    let hA : ∀ k ∈ (∅ : Finset ↥(Finset.Icc (1 : ℕ) N)), (0 : Fin (N + 1)).val < k.val := by simp
    let E := walkPinningTiltedExpectation (by decide : 0 < 3) (0 : Fin (N + 1)) ∅ hA
    (∀ i c, E (fun s => (stepDisplacement (s i) c : ℝ)) = 0) ∧
    (∀ U : Fin N → Fin 3 → ℝ,
      E (fun s => (∑ p : Fin N × Fin 3, U p.1 p.2 * (stepDisplacement (s p.1) p.2 : ℝ)) ^ 2) ≤
        ∑ p : Fin N × Fin 3, U p.1 p.2 ^ 2) ∧
    (∀ (M : Fin N → Fin N → ℝ), (∀ i j, 0 ≤ M i j) → (∀ i, M i i = 0) →
      (∀ i j, M i j = M j i) →
      let Q : WalkSteps 3 N → ℝ := fun s => ∑ p : Fin N × Fin N,
        M p.1 p.2 * ∑ c : Fin 3, (stepDisplacement (s p.1) c : ℝ) * (stepDisplacement (s p.2) c : ℝ)
      E (fun s => (Q s - E Q) ^ 2) ≤ 18 * ∑ p : Fin N × Fin N, M p.1 p.2 ^ 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i c
    exact tilted_expectation_empty_coordinate_eq_zero (by decide) _ _ i c
  · intro U
    exact tilted_expectation_empty_linear_sq_le (by decide) _ _ U
  · intro M _hMn hMd hMs
    exact tilted_expectation_empty_quadratic_variance_le (by decide) _ _ M hMd hMs

/-- The three explicit coordinate moment properties for a short actual modified interval. -/
theorem tilted_expectation_one_interval_vector_moments {r : ℕ} (hr : 0 < r) :
    let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
    let E := walkPinningTiltedExpectation (by decide : 0 < 3) (0 : Fin (r + 1)) A
      (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)
    (∀ i c, E (fun s => (stepDisplacement (s i) c : ℝ)) = 0) ∧
    (∀ U : Fin r → Fin 3 → ℝ,
      E (fun s => (∑ p : Fin r × Fin 3, U p.1 p.2 * (stepDisplacement (s p.1) p.2 : ℝ)) ^ 2) ≤
        ∑ p : Fin r × Fin 3, U p.1 p.2 ^ 2) ∧
    (∀ (M : Fin r → Fin r → ℝ), (∀ i j, 0 ≤ M i j) → (∀ i, M i i = 0) →
      (∀ i j, M i j = M j i) →
      let Q : WalkSteps 3 r → ℝ := fun s => ∑ p : Fin r × Fin r,
        M p.1 p.2 * ∑ c : Fin 3, (stepDisplacement (s p.1) c : ℝ) * (stepDisplacement (s p.2) c : ℝ)
      E (fun s => (Q s - E Q) ^ 2) ≤ 18 * ∑ p : Fin r × Fin r, M p.1 p.2 ^ 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i c
    exact tilted_expectation_one_interval_coordinate_eq_zero (by decide) hr i c
  · intro U
    exact tilted_expectation_one_interval_linear_sq_le hr U
  · intro M hMn hMd hMs
    exact tilted_expectation_one_interval_quadratic_variance_le (by decide) hr M hMn hMd hMs

/-- A selected interval inside a longer walk has the same three moment bounds after adding its free prefix and tail. -/
theorem tilted_expectation_singleton_three_blocks_vector_moments
    (a r t : ℕ) (hr : 0 < r) :
    let N := a + (r + t)
    let k : ↥(Finset.Icc (1 : ℕ) N) := ⟨a + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let base : Fin (N + 1) := ⟨a, by omega⟩
    let hK : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), base.val < j.val := by
      intro j hj
      have he := Finset.mem_singleton.mp hj
      subst j
      exact Nat.lt_add_of_pos_right hr
    let E := walkPinningTiltedExpectation (by decide : 0 < 3) base {k} hK
    (∀ i c, E (fun s => (stepDisplacement (s i) c : ℝ)) = 0) ∧
    (∀ U : Fin N → Fin 3 → ℝ,
      E (fun s => (∑ p : Fin N × Fin 3, U p.1 p.2 * (stepDisplacement (s p.1) p.2 : ℝ)) ^ 2) ≤
        ∑ p : Fin N × Fin 3, U p.1 p.2 ^ 2) ∧
    (∀ (M : Fin N → Fin N → ℝ), (∀ i j, 0 ≤ M i j) → (∀ i, M i i = 0) →
      (∀ i j, M i j = M j i) →
      let Q : WalkSteps 3 N → ℝ := fun s => ∑ p : Fin N × Fin N,
        M p.1 p.2 * ∑ c : Fin 3, (stepDisplacement (s p.1) c : ℝ) * (stepDisplacement (s p.2) c : ℝ)
      E (fun s => (Q s - E Q) ^ 2) ≤ 18 * ∑ p : Fin N × Fin N, M p.1 p.2 ^ 2) := by
  dsimp only
  let mkE : ∀ {n : ℕ} (b : Fin (n + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) n)),
      (∀ j ∈ A, b.val < j.val) → (WalkSteps 3 n → ℝ) →ₗ[ℝ] ℝ :=
    fun {n} b A hA =>
      { toFun := walkPinningTiltedExpectation (by decide : 0 < 3) b A hA
        map_add' F G := tilted_expectation_add (by decide) b A hA F G
        map_smul' c F := tilted_expectation_const_mul (by decide) b A hA c F }
  let freeE (n : ℕ) := mkE (0 : Fin (n + 1)) ∅ (by simp)
  let L := freeE a
  let T := freeE t
  let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
  let hA : ∀ j ∈ A, (0 : Fin (r + 1)).val < j.val :=
    fun j _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp j.property).1
  let R := mkE (0 : Fin (r + 1)) A hA
  let ξ (n : ℕ) (s : WalkSteps 3 n) (i : Fin n) (c : Fin 3) : ℝ :=
    (stepDisplacement (s i) c : ℝ)
  have hLn : L (fun _ => 1) = 1 := tilted_expectation_const (by decide) _ _ _ 1
  have hRn : R (fun _ => 1) = 1 := tilted_expectation_const (by decide) _ _ _ 1
  have hTn : T (fun _ => 1) = 1 := tilted_expectation_const (by decide) _ _ _ 1
  have hLp : ∀ F : WalkSteps 3 a → ℝ, (∀ s, 0 ≤ F s) → 0 ≤ L F := by
    intro F hF
    exact tilted_expectation_nonneg (by decide) _ _ _ F hF
  have hRp : ∀ F : WalkSteps 3 r → ℝ, (∀ s, 0 ≤ F s) → 0 ≤ R F := by
    intro F hF
    exact tilted_expectation_nonneg (by decide) _ _ _ F hF
  have hLa := tilted_expectation_empty_vector_moments a
  have hRr := tilted_expectation_one_interval_vector_moments hr
  have hTt := tilted_expectation_empty_vector_moments t
  let K : ((WalkSteps 3 r × WalkSteps 3 t) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F => R (fun v => T (fun w => F (v, w)))
      map_add' F G := by
        change R (fun v => T (fun w => F (v, w) + G (v, w))) = _
        simp_rw [linear_expectation_add]
      map_smul' c F := by
        change R (fun v => T (fun w => c * F (v, w))) = c * R (fun v => T (fun w => F (v, w)))
        simp_rw [linear_expectation_const_mul] }
  have hKn : K (fun _ => 1) = 1 := by
    change R (fun v => T (fun _ => 1)) = 1
    simp_rw [linear_expectation_const T hTn]
    exact hRn
  let Zrt (s : WalkSteps 3 r × WalkSteps 3 t) := Sum.elim (ξ r s.1) (ξ t s.2)
  have hRT := independent_joined_vector_moments R T hRn hTn hRp (ξ r) (ξ t)
    hRr.1 hTt.1 hRr.2.1 hTt.2.1 hRr.2.2 hTt.2.2
  have hK0 : ∀ i c, K (fun s => Zrt s i c) = 0 := hRT.1
  have hK1 : ∀ U : (Fin r ⊕ Fin t) → Fin 3 → ℝ,
      K (fun s => (∑ p : (Fin r ⊕ Fin t) × Fin 3, U p.1 p.2 * Zrt s p.1 p.2) ^ 2) ≤
        ∑ p : (Fin r ⊕ Fin t) × Fin 3, U p.1 p.2 ^ 2 := hRT.2.1
  have hK2 : ∀ (M : (Fin r ⊕ Fin t) → (Fin r ⊕ Fin t) → ℝ),
      (∀ i j, 0 ≤ M i j) → (∀ i, M i i = 0) → (∀ i j, M i j = M j i) →
      let Q : (WalkSteps 3 r × WalkSteps 3 t) → ℝ := fun s =>
        ∑ p : (Fin r ⊕ Fin t) × (Fin r ⊕ Fin t), M p.1 p.2 * ∑ c : Fin 3, Zrt s p.1 c * Zrt s p.2 c
      K (fun s => (Q s - K Q) ^ 2) ≤ 18 * ∑ p : (Fin r ⊕ Fin t) × (Fin r ⊕ Fin t), M p.1 p.2 ^ 2 := hRT.2.2
  let J : ((WalkSteps 3 a × (WalkSteps 3 r × WalkSteps 3 t)) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F => L (fun u => K (fun vw => F (u, vw)))
      map_add' F G := by
        change L (fun u => K (fun vw => F (u, vw) + G (u, vw))) = _
        simp_rw [linear_expectation_add]
      map_smul' c F := by
        change L (fun u => K (fun vw => c * F (u, vw))) = c * L (fun u => K (fun vw => F (u, vw)))
        simp_rw [linear_expectation_const_mul] }
  let Z (s : WalkSteps 3 a × (WalkSteps 3 r × WalkSteps 3 t)) := Sum.elim (ξ a s.1) (Zrt s.2)
  have hLK := independent_joined_vector_moments L K hLn hKn hLp (ξ a) Zrt
    hLa.1 hK0 hLa.2.1 hK1 hLa.2.2 hK2
  let e : (Fin a ⊕ (Fin r ⊕ Fin t)) ≃ Fin (a + (r + t)) :=
    (Equiv.sumCongr (Equiv.refl (Fin a)) (finSumFinEquiv : (Fin r ⊕ Fin t) ≃ Fin (r + t))).trans finSumFinEquiv
  have hstep (s : WalkSteps 3 a × (WalkSteps 3 r × WalkSteps 3 t))
      (i : Fin (a + (r + t))) (c : Fin 3) :
      Z s (e.symm i) c = (stepDisplacement ((Fin.append s.1 (Fin.append s.2.1 s.2.2)) i) c : ℝ) := by
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [e.symm_apply_apply]
    cases j with
    | inl j =>
      change (stepDisplacement (s.1 j) c : ℝ) = _
      have he : e (.inl j) = Fin.castAdd (r + t) j := by
        change finSumFinEquiv (.inl j) = _
        exact finSumFinEquiv_apply_left j
      rw [he, Fin.append_left]
    | inr j =>
      cases j with
      | inl j =>
        change (stepDisplacement (s.2.1 j) c : ℝ) = _
        have he : e (.inr (.inl j)) = Fin.natAdd a (Fin.castAdd t j) := by
          change finSumFinEquiv (.inr (finSumFinEquiv (.inl j))) = _
          rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        rw [he, Fin.append_right, Fin.append_left]
      | inr j =>
        change (stepDisplacement (s.2.2 j) c : ℝ) = _
        have he : e (.inr (.inr j)) = Fin.natAdd a (Fin.natAdd r j) := by
          change finSumFinEquiv (.inr (finSumFinEquiv (.inr j))) = _
          rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right]
        rw [he, Fin.append_right, Fin.append_right]
  have hprops := vector_moments_reindex J Z e hLK.1 hLK.2.1 hLK.2.2
  simp_rw [hstep] at hprops
  let n := a + (r + t)
  let k : ↥(Finset.Icc (1 : ℕ) n) := ⟨a + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let base : Fin (n + 1) := ⟨a, by omega⟩
  have hk : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) n)), base.val < j.val := by
    intro j hj
    have he := Finset.mem_singleton.mp hj
    subst j
    exact Nat.lt_add_of_pos_right hr
  let EN := walkPinningTiltedExpectation (by decide : 0 < 3) base {k} hk
  have htransfer (F : WalkSteps 3 n → ℝ) :
      EN F = J (fun s => F (Fin.append s.1 (Fin.append s.2.1 s.2.2))) := by
    change walkPinningTiltedExpectation (by decide : 0 < 3) base {k} hk F =
      L (fun u => R (fun v => T (fun w => F (Fin.append u (Fin.append v w)))))
    rw [tilted_expectation_singleton_three_blocks (by decide : 0 < 3) a r t hr F]
    have hLav (H : WalkSteps 3 a → ℝ) : L H = (∑ u, H u) / (2 * (3 : ℝ)) ^ a :=
      tilted_expectation_empty_eq_average (by decide) _ _ H
    have hTav (H : WalkSteps 3 t → ℝ) : T H = (∑ w, H w) / (2 * (3 : ℝ)) ^ t :=
      tilted_expectation_empty_eq_average (by decide) _ _ H
    change (∑ u : WalkSteps 3 a,
      R (fun v => (∑ w : WalkSteps 3 t, F (Fin.append u (Fin.append v w))) / (2 * (3 : ℝ)) ^ t)) /
      (2 * (3 : ℝ)) ^ a = L (fun u => R (fun v => T (fun w => F (Fin.append u (Fin.append v w)))))
    rw [hLav]
    simp_rw [hTav]

  refine ⟨?_, ?_, ?_⟩
  · intro i c
    change EN (fun s => (stepDisplacement (s i) c : ℝ)) = 0
    rw [htransfer]
    exact hprops.1 i c
  · intro U
    change EN (fun s => (∑ p : Fin n × Fin 3, U p.1 p.2 * (stepDisplacement (s p.1) p.2 : ℝ)) ^ 2) ≤ _
    rw [htransfer]
    exact hprops.2.1 U
  · intro M hMn hMd hMs
    let Q (s : WalkSteps 3 n) : ℝ := ∑ p : Fin n × Fin n,
      M p.1 p.2 * ∑ c : Fin 3, (stepDisplacement (s p.1) c : ℝ) * (stepDisplacement (s p.2) c : ℝ)
    change EN (fun s => (Q s - EN Q) ^ 2) ≤ _
    rw [htransfer Q, htransfer]
    exact hprops.2.2 M hMn hMd hMs

/-- The actual one-meeting modified law has uniform coordinate moment bounds at every base and horizon. -/
theorem tilted_expectation_singleton_vector_moments {N : ℕ}
    (a : Fin (N + 1)) (k : ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), a.val < j.val) :
    let E := walkPinningTiltedExpectation (by decide : 0 < 3) a {k} hA
    (∀ i c, E (fun s => (stepDisplacement (s i) c : ℝ)) = 0) ∧
    (∀ U : Fin N → Fin 3 → ℝ,
      E (fun s => (∑ p : Fin N × Fin 3, U p.1 p.2 * (stepDisplacement (s p.1) p.2 : ℝ)) ^ 2) ≤
        ∑ p : Fin N × Fin 3, U p.1 p.2 ^ 2) ∧
    (∀ (M : Fin N → Fin N → ℝ), (∀ i j, 0 ≤ M i j) → (∀ i, M i i = 0) →
      (∀ i j, M i j = M j i) →
      let Q : WalkSteps 3 N → ℝ := fun s => ∑ p : Fin N × Fin N,
        M p.1 p.2 * ∑ c : Fin 3, (stepDisplacement (s p.1) c : ℝ) * (stepDisplacement (s p.2) c : ℝ)
      E (fun s => (Q s - E Q) ^ 2) ≤ 18 * ∑ p : Fin N × Fin N, M p.1 p.2 ^ 2) := by
  rcases a with ⟨a, ha⟩
  rcases k with ⟨k, hk⟩
  have hak : a < k := hA ⟨k, hk⟩ (Finset.mem_singleton_self _)
  have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
  obtain ⟨r, hkr⟩ := Nat.exists_eq_add_of_le hak.le
  obtain ⟨t, hNt⟩ := Nat.exists_eq_add_of_le hkN
  have hN : N = a + (r + t) := by omega
  clear hNt
  subst N
  subst k
  have hr : 0 < r := by omega
  exact tilted_expectation_singleton_three_blocks_vector_moments a r t hr

/-- Selecting complementary coordinates from independent centered vectors keeps every coordinate centered. -/
theorem independent_mixed_coordinate_eq_zero {Ω Ψ ι : Type*}
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (R : (Ψ → ℝ) →ₗ[ℝ] ℝ)
    (hL : L (fun _ => 1) = 1) (hR : R (fun _ => 1) = 1)
    (X : Ω → ι → Fin 3 → ℝ) (Y : Ψ → ι → Fin 3 → ℝ)
    (hX : ∀ i a, L (fun x => X x i a) = 0)
    (hY : ∀ i a, R (fun y => Y y i a) = 0)
    (P : ι → Prop) [DecidablePred P] (i : ι) (a : Fin 3) :
    L (fun x => R (fun y => if P i then X x i a else Y y i a)) = 0 := by
  by_cases hi : P i
  · simp only [hi, ite_true]
    simp_rw [linear_expectation_const R hR]
    exact hX i a
  · simp only [hi, ite_false, hY]
    exact linear_expectation_const L hL 0

/-- Complementary coordinate selection preserves the linear second-moment constant. -/
theorem independent_mixed_linear_sq_le {Ω Ψ ι : Type*}
    [Fintype Ω] [Fintype Ψ] [Fintype ι]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (R : (Ψ → ℝ) →ₗ[ℝ] ℝ)
    (hL : L (fun _ => 1) = 1) (hR : R (fun _ => 1) = 1)
    (X : Ω → ι → Fin 3 → ℝ) (Y : Ψ → ι → Fin 3 → ℝ)
    (hY0 : ∀ i a, R (fun y => Y y i a) = 0)
    (hX : ∀ U : ι → Fin 3 → ℝ,
      L (fun x => (∑ p : ι × Fin 3, U p.1 p.2 * X x p.1 p.2) ^ 2) ≤
        ∑ p : ι × Fin 3, U p.1 p.2 ^ 2)
    (hY : ∀ U : ι → Fin 3 → ℝ,
      R (fun y => (∑ p : ι × Fin 3, U p.1 p.2 * Y y p.1 p.2) ^ 2) ≤
        ∑ p : ι × Fin 3, U p.1 p.2 ^ 2)
    (P : ι → Prop) [DecidablePred P] (U : ι → Fin 3 → ℝ) :
    L (fun x => R (fun y =>
      (∑ p : ι × Fin 3, U p.1 p.2 * (if P p.1 then X x p.1 p.2 else Y y p.1 p.2)) ^ 2)) ≤
      ∑ p : ι × Fin 3, U p.1 p.2 ^ 2 := by
  let V : (ι ⊕ ι) → Fin 3 → ℝ := Sum.elim
    (fun i a => if P i then U i a else 0) (fun i a => if P i then 0 else U i a)
  have hp (x : Ω) (y : Ψ) :
      (∑ p : (ι ⊕ ι) × Fin 3, V p.1 p.2 * Sum.elim (X x) (Y y) p.1 p.2) =
      ∑ p : ι × Fin 3, U p.1 p.2 * (if P p.1 then X x p.1 p.2 else Y y p.1 p.2) := by
    rw [finite_sum_vector_linear_split, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [V, Sum.elim_inl, Sum.elim_inr]
    by_cases hi : P p.1 <;> simp only [hi, ite_true, ite_false, zero_mul, zero_add, add_zero]
  have hnorm : (∑ p : (ι ⊕ ι) × Fin 3, V p.1 p.2 ^ 2) =
      ∑ p : ι × Fin 3, U p.1 p.2 ^ 2 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_sum_type]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [V, Sum.elim_inl, Sum.elim_inr]
    by_cases hi : P i <;> simp only [hi, ite_true, ite_false, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, add_zero]
  have h := linear_expectation_independent_linear_sq_le L R hL hR X Y hY0 hX hY V
  simpa only [hp, hnorm] using h

/-- The variance assembly for complementary coordinates uses the two explicitly restricted internal variance estimates. -/
theorem independent_mixed_quadratic_variance_assembly {Ω Ψ ι : Type*}
    [Fintype Ω] [Fintype Ψ] [Fintype ι]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (R : (Ψ → ℝ) →ₗ[ℝ] ℝ)
    (hL : L (fun _ => 1) = 1) (hR : R (fun _ => 1) = 1)
    (hLpos : ∀ F : Ω → ℝ, (∀ x, 0 ≤ F x) → 0 ≤ L F)
    (X : Ω → ι → Fin 3 → ℝ) (Y : Ψ → ι → Fin 3 → ℝ)
    (hX0 : ∀ i a, L (fun x => X x i a) = 0)
    (hY0 : ∀ i a, R (fun y => Y y i a) = 0)
    (hX1 : ∀ U : ι → Fin 3 → ℝ,
      L (fun x => (∑ p : ι × Fin 3, U p.1 p.2 * X x p.1 p.2) ^ 2) ≤
        ∑ p : ι × Fin 3, U p.1 p.2 ^ 2)
    (hY1 : ∀ U : ι → Fin 3 → ℝ,
      R (fun y => (∑ p : ι × Fin 3, U p.1 p.2 * Y y p.1 p.2) ^ 2) ≤
        ∑ p : ι × Fin 3, U p.1 p.2 ^ 2)
    (P : ι → Prop) [DecidablePred P] (M : ι → ι → ℝ) (hM : ∀ i j, M i j = M j i)
    (hQX :
      let Q : Ω → ℝ := fun x => ∑ p : ι × ι,
        (if P p.1 ∧ P p.2 then M p.1 p.2 else 0) * ∑ a : Fin 3, X x p.1 a * X x p.2 a;
      L (fun x => (Q x - L Q) ^ 2) ≤
        18 * ∑ p : ι × ι, (if P p.1 ∧ P p.2 then M p.1 p.2 else 0) ^ 2)
    (hQY :
      let Q : Ψ → ℝ := fun y => ∑ p : ι × ι,
        (if ¬ P p.1 ∧ ¬ P p.2 then M p.1 p.2 else 0) * ∑ a : Fin 3, Y y p.1 a * Y y p.2 a;
      R (fun y => (Q y - R Q) ^ 2) ≤
        18 * ∑ p : ι × ι, (if ¬ P p.1 ∧ ¬ P p.2 then M p.1 p.2 else 0) ^ 2) :
    let Q : Ω → Ψ → ℝ := fun x y => ∑ p : ι × ι, M p.1 p.2 * ∑ a : Fin 3,
      (if P p.1 then X x p.1 a else Y y p.1 a) * (if P p.2 then X x p.2 a else Y y p.2 a)
    let E : (Ω → Ψ → ℝ) → ℝ := fun F => L (fun x => R (F x))
    E (fun x y => (Q x y - E Q) ^ 2) ≤ 18 * ∑ p : ι × ι, M p.1 p.2 ^ 2 := by
  let K : (ι ⊕ ι) → (ι ⊕ ι) → ℝ := fun i j => match i, j with
    | .inl i, .inl j => if P i ∧ P j then M i j else 0
    | .inl i, .inr j => if P i ∧ ¬ P j then M i j else 0
    | .inr i, .inl j => if ¬ P i ∧ P j then M i j else 0
    | .inr i, .inr j => if ¬ P i ∧ ¬ P j then M i j else 0
  have hK : ∀ i j, K i j = K j i := by
    intro i j
    cases i <;> cases j <;> rename_i i j
    all_goals
      dsimp only [K]
      rw [hM i j]
      simp only [and_comm]
  have hsplit (F : (ι ⊕ ι) → (ι ⊕ ι) → ℝ) :
      (∑ p : (ι ⊕ ι) × (ι ⊕ ι), F p.1 p.2) =
      (∑ p : ι × ι, F (.inl p.1) (.inl p.2)) +
      (∑ p : ι × ι, F (.inr p.1) (.inr p.2)) +
      (∑ p : ι × ι, F (.inl p.1) (.inr p.2)) +
      (∑ p : ι × ι, F (.inr p.1) (.inl p.2)) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Finset.sum_add_distrib]
    ring
  have hnorm : (∑ p : (ι ⊕ ι) × (ι ⊕ ι), K p.1 p.2 ^ 2) =
      ∑ p : ι × ι, M p.1 p.2 ^ 2 := by
    rw [hsplit (fun i j => K i j ^ 2)]
    dsimp only [K]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hi : P p.1 <;> by_cases hj : P p.2 <;> simp [hi, hj]
  let QK (x : Ω) (y : Ψ) : ℝ := ∑ p : (ι ⊕ ι) × (ι ⊕ ι), K p.1 p.2 *
    ∑ a : Fin 3, Sum.elim (X x) (Y y) p.1 a * Sum.elim (X x) (Y y) p.2 a
  let Q (x : Ω) (y : Ψ) : ℝ := ∑ p : ι × ι, M p.1 p.2 * ∑ a : Fin 3,
    (if P p.1 then X x p.1 a else Y y p.1 a) * (if P p.2 then X x p.2 a else Y y p.2 a)
  have hQ (x : Ω) (y : Ψ) : QK x y = Q x y := by
    change (∑ p : (ι ⊕ ι) × (ι ⊕ ι), K p.1 p.2 *
      ∑ a : Fin 3, Sum.elim (X x) (Y y) p.1 a * Sum.elim (X x) (Y y) p.2 a) = _
    rw [hsplit (fun i j => K i j *
      ∑ a : Fin 3, Sum.elim (X x) (Y y) i a * Sum.elim (X x) (Y y) j a)]
    dsimp only [K, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    change (∑ p : ι × ι, _) = ∑ p : ι × ι, _
    apply Finset.sum_congr rfl
    intro p _
    by_cases hi : P p.1 <;> by_cases hj : P p.2 <;> simp [hi, hj]
  have h := independent_quadratic_variance_assembly L R hL hR hLpos X Y hX0 hY0 hX1 hY1 K hK hQX hQY
  change L (fun x => R (fun y => (QK x y - L (fun v => R (fun w => QK v w))) ^ 2)) ≤ _ at h
  simp_rw [hQ] at h
  rw [hnorm] at h
  exact h

/-- Actual conditional walk laws have uniformly bounded coordinate and quadratic moments. -/
theorem tilted_expectation_vector_moments {N : ℕ}
    (a : Fin (N + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ j ∈ A, a.val < j.val) :
    let E := walkPinningTiltedExpectation (by decide : 0 < 3) a A hA
    (∀ i c, E (fun s => (stepDisplacement (s i) c : ℝ)) = 0) ∧
    (∀ U : Fin N → Fin 3 → ℝ,
      E (fun s => (∑ p : Fin N × Fin 3, U p.1 p.2 * (stepDisplacement (s p.1) p.2 : ℝ)) ^ 2) ≤
        ∑ p : Fin N × Fin 3, U p.1 p.2 ^ 2) ∧
    (∀ (M : Fin N → Fin N → ℝ), (∀ i j, 0 ≤ M i j) → (∀ i, M i i = 0) →
      (∀ i j, M i j = M j i) →
      let Q : WalkSteps 3 N → ℝ := fun s => ∑ p : Fin N × Fin N,
        M p.1 p.2 * ∑ c : Fin 3, (stepDisplacement (s p.1) c : ℝ) * (stepDisplacement (s p.2) c : ℝ)
      E (fun s => (Q s - E Q) ^ 2) ≤ 18 * ∑ p : Fin N × Fin N, M p.1 p.2 ^ 2) := by
  revert hA
  induction A using Finset.induction_on_max with
  | empty =>
    intro hA
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro i c
      exact tilted_expectation_empty_coordinate_eq_zero (by decide) a hA i c
    · intro U
      exact tilted_expectation_empty_linear_sq_le (by decide) a hA U
    · intro M _hMn hMd hMs
      exact tilted_expectation_empty_quadratic_variance_le (by decide) a hA M hMd hMs
  | insert k A hmax ih =>
    intro hA
    dsimp only
    let m := max a (walkPinningPreviousMarkedTime A k)
    let hA' : ∀ j ∈ A, a.val < j.val := fun j hj => hA j (Finset.mem_insert_of_mem hj)
    have hkm : m.val < k.val := max_lt (hA k (Finset.mem_insert_self k A))
      (walkPinningPreviousMarkedTime_lt A k)
    let hk : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), m.val < j.val := by
      intro j hj
      have hjk : j = k := Finset.mem_singleton.mp hj
      subst j
      exact hkm
    let L : (WalkSteps 3 N → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := walkPinningTiltedExpectation (by decide : 0 < 3) a A hA'
        map_add' F G := tilted_expectation_add (by decide) a A hA' F G
        map_smul' c F := tilted_expectation_const_mul (by decide) a A hA' c F }
    let R : (WalkSteps 3 N → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := walkPinningTiltedExpectation (by decide : 0 < 3) m {k} hk
        map_add' F G := tilted_expectation_add (by decide) m {k} hk F G
        map_smul' c F := tilted_expectation_const_mul (by decide) m {k} hk c F }
    let ξ (s : WalkSteps 3 N) (i : Fin N) (c : Fin 3) : ℝ := (stepDisplacement (s i) c : ℝ)
    let P : Fin N → Prop := fun i => i.val < m.val
    have hLn : L (fun _ => 1) = 1 := tilted_expectation_const (by decide) _ _ _ 1
    have hRn : R (fun _ => 1) = 1 := tilted_expectation_const (by decide) _ _ _ 1
    have hLp : ∀ F : WalkSteps 3 N → ℝ, (∀ s, 0 ≤ F s) → 0 ≤ L F := by
      intro F hF
      exact tilted_expectation_nonneg (by decide) _ _ _ F hF
    have hX := ih hA'
    have hY := tilted_expectation_singleton_vector_moments m k hk
    have htransfer (F : WalkSteps 3 N → ℝ) :
        walkPinningTiltedExpectation (by decide : 0 < 3) a (insert k A) hA F =
          L (fun s => R (fun t => F (fun i => if P i then s i else t i))) := by
      exact tilted_expectation_insert_resampling (by decide) a A k hmax hA F
    have hcoord (s t : WalkSteps 3 N) (i : Fin N) (c : Fin 3) :
        ξ (fun j => if P j then s j else t j) i c = if P i then ξ s i c else ξ t i c := by
      dsimp only [ξ]
      split_ifs <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · intro i c
      rw [htransfer]
      change L (fun s => R (fun t => ξ (fun j => if P j then s j else t j) i c)) = 0
      simp_rw [hcoord]
      exact independent_mixed_coordinate_eq_zero L R hLn hRn ξ ξ hX.1 hY.1 P i c
    · intro U
      rw [htransfer]
      change L (fun s => R (fun t =>
        (∑ p : Fin N × Fin 3, U p.1 p.2 * ξ (fun j => if P j then s j else t j) p.1 p.2) ^ 2)) ≤ _
      simp_rw [hcoord]
      exact independent_mixed_linear_sq_le L R hLn hRn ξ ξ hY.1 hX.2.1 hY.2.1 P U
    · intro M hMn hMd hMs
      let Q : WalkSteps 3 N → ℝ := fun s => ∑ p : Fin N × Fin N,
        M p.1 p.2 * ∑ c : Fin 3, ξ s p.1 c * ξ s p.2 c
      let Qmix (s t : WalkSteps 3 N) : ℝ := ∑ p : Fin N × Fin N,
        M p.1 p.2 * ∑ c : Fin 3,
          (if P p.1 then ξ s p.1 c else ξ t p.1 c) *
          (if P p.2 then ξ s p.2 c else ξ t p.2 c)
      have hQ (s t : WalkSteps 3 N) : Q (fun j => if P j then s j else t j) = Qmix s t := by
        dsimp only [Q, Qmix]
        simp_rw [hcoord]
      have hmean : walkPinningTiltedExpectation (by decide : 0 < 3) a (insert k A) hA Q =
          L (fun s => R (fun t => Qmix s t)) := by
        rw [htransfer]
        simp_rw [hQ]
      have hleft := hX.2.2 (fun i j => if P i ∧ P j then M i j else 0)
        (fun i j => by split_ifs <;> simp_all only [le_refl])
        (fun i => by simp only [hMd, ite_self])
        (fun i j => by rw [hMs i j]; simp only [and_comm])
      have hright := hY.2.2 (fun i j => if ¬ P i ∧ ¬ P j then M i j else 0)
        (fun i j => by split_ifs <;> simp_all only [le_refl])
        (fun i => by simp only [hMd, ite_self])
        (fun i j => by rw [hMs i j]; simp only [and_comm])
      have h := independent_mixed_quadratic_variance_assembly L R hLn hRn hLp ξ ξ
        hX.1 hY.1 hX.2.1 hY.2.1 P M hMs hleft hright
      change walkPinningTiltedExpectation (by decide : 0 < 3) a (insert k A) hA
        (fun s => (Q s - walkPinningTiltedExpectation (by decide : 0 < 3) a (insert k A) hA Q) ^ 2) ≤ _
      rw [htransfer]
      simp_rw [hQ, hmean]
      exact h

/-- Every actual modified finite law has a uniform variance bound for the first quadratic block. -/
theorem tilted_expectation_block_quadratic_variance_uniform (L : ℕ+)
    (a : Fin (L.val + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) L.val))
    (hA : ∀ j ∈ A, a.val < j.val) :
    let F : WalkSteps 3 L.val → ℝ :=
      fun s => walkPinningBlockQuadraticForm (by decide : 0 < 3) L s 1 (by simp)
    walkPinningTiltedExpectation (by decide : 0 < 3) a A hA
      (fun s => (F s - walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F) ^ 2) ≤
        36 * (1 + (Real.log 2)⁻¹) := by
  dsimp only
  let E : (WalkSteps 3 L.val → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := walkPinningTiltedExpectation (by decide : 0 < 3) a A hA
      map_add' F G := tilted_expectation_add (by decide) a A hA F G
      map_smul' c F := tilted_expectation_const_mul (by decide) a A hA c F }
  let ξ (s : WalkSteps 3 L.val) (i : Fin L.val) (c : Fin 3) : ℝ := (stepDisplacement (s i) c : ℝ)
  let e := timeIndexEquiv L.val
  have hp := tilted_expectation_vector_moments a A hA
  have h := (vector_moments_reindex E ξ e hp.1 hp.2.1 hp.2.2).2.2
    (walkPinningChangeMatrixEntry L) (walkPinningChangeMatrixEntry_nonneg L)
    (walkPinningChangeMatrixEntry_diag L) (walkPinningChangeMatrixEntry_comm L)
  let Q (s : WalkSteps 3 L.val) : ℝ :=
    ∑ p : ↥(Finset.Icc (1 : ℕ) L.val) × ↥(Finset.Icc (1 : ℕ) L.val),
      walkPinningChangeMatrixEntry L p.1 p.2 * realStepDot (s (e.symm p.1)) (s (e.symm p.2))
  let F : WalkSteps 3 L.val → ℝ := fun s => walkPinningBlockQuadraticForm (by decide : 0 < 3) L s 1 (by simp)
  have hF : F = fun s => -Q s := by
    funext s
    exact block_quadratic_first_as_steps (by decide) L s
  have hEF : E F = -E Q := by
    rw [hF]
    exact map_neg E Q
  have hpoint : (fun s => (F s - E F) ^ 2) = fun s => (Q s - E Q) ^ 2 := by
    funext s
    rw [hEF, hF]
    ring
  change E (fun s => (F s - E F) ^ 2) ≤ _
  rw [hpoint]
  change E (fun s => (Q s - E Q) ^ 2) ≤
    18 * ∑ p : ↥(Finset.Icc (1 : ℕ) L.val) × ↥(Finset.Icc (1 : ℕ) L.val),
      (walkPinningChangeMatrixEntry L p.1 p.2) ^ 2 at h
  refine h.trans ?_
  rw [Fintype.sum_prod_type]
  have hs := change_matrix_square_sum_uniform L
  nlinarith

/-- Averaging over the actual conditional renewal law preserves the uniform variance bound. -/
theorem conditional_renewal_block_quadratic_variance_uniform (L : ℕ+)
    (a b : Fin (L.val + 1)) (hab : a ≤ b) :
    let F : WalkSteps 3 L.val → ℝ :=
      fun s => walkPinningBlockQuadraticForm (by decide : 0 < 3) L s 1 (by simp)
    walkPinningConditionalRenewalExpectation (by decide : 0 < 3) (by decide : 3 ≤ 3) a b hab
      (fun A hA => walkPinningTiltedExpectation (by decide : 0 < 3) a A hA
        (fun s => (F s - walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F) ^ 2)) ≤
          36 * (1 + (Real.log 2)⁻¹) := by
  dsimp only
  calc
    _ ≤ walkPinningConditionalRenewalExpectation (by decide : 0 < 3) (by decide : 3 ≤ 3)
        a b hab (fun _ _ => 36 * (1 + (Real.log 2)⁻¹)) :=
      conditional_renewal_expectation_mono (by decide) (by decide) a b hab _ _
        (fun A hA => tilted_expectation_block_quadratic_variance_uniform L a A hA)
    _ = _ := conditional_renewal_expectation_const (by decide) (by decide) a b hab _

/-- The exact approved conditional variance rate follows from the uniform finite bound. -/
theorem walk_pinning_conditional_variance_bound {ε : ℝ} :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ+, 1 < L.val →
      ∀ a b : Fin (L.val + 1), ∀ hab : a ≤ b, 1 ≤ a.val →
        ε * (L.val : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) →
        let F : WalkSteps 3 L.val → ℝ :=
          fun s => walkPinningBlockQuadraticForm (by decide : 0 < 3) L s 1 (by simp)
        walkPinningConditionalRenewalExpectation (by decide : 0 < 3) (by decide : 3 ≤ 3)
          a b hab (fun A hA =>
            walkPinningTiltedExpectation (by decide : 0 < 3) a A hA
              (fun s => (F s - walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F) ^ 2)) ≤
          C * Real.rpow (Real.log (L.val : ℝ)) ((3 : ℝ) / 4) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < Real.rpow (Real.log 2) ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hlog2 _
  let K : ℝ := 36 * (1 + (Real.log 2)⁻¹)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K / Real.rpow (Real.log 2) ((3 : ℝ) / 4), div_pos hK hp, ?_⟩
  intro L hL a b hab _ha _hinterval
  have h2L : (2 : ℝ) ≤ (L.val : ℝ) := by exact_mod_cast hL
  have hlogs : Real.log 2 ≤ Real.log (L.val : ℝ) := Real.log_le_log (by norm_num) h2L
  have hrpow : Real.rpow (Real.log 2) ((3 : ℝ) / 4) ≤
      Real.rpow (Real.log (L.val : ℝ)) ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hlog2.le hlogs (by norm_num)
  have hbase := conditional_renewal_block_quadratic_variance_uniform L a b hab
  refine hbase.trans ?_
  change K ≤ (K / Real.rpow (Real.log 2) ((3 : ℝ) / 4)) * Real.rpow (Real.log (L.val : ℝ)) ((3 : ℝ) / 4)
  calc
    _ = (K / Real.rpow (Real.log 2) ((3 : ℝ) / 4)) * Real.rpow (Real.log 2) ((3 : ℝ) / 4) :=
      (div_mul_cancel₀ K hp.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hrpow (div_nonneg hK.le hp.le)

end
end LeanPractice.PathOverlap.Providers
