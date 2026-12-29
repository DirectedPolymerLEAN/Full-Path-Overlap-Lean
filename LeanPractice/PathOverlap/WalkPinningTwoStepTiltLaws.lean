module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltExpectation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Laws of the approved two-step tilted finite walk

These ordinary proofs use the actual frozen pair factor, density and expectation.
They cover zero tilt, the empty horizon and odd horizons.  The path-mass
recurrences express the uniform next step after an even time and the prescribed
pair-factor next step after an odd time.  They do not prove a Green-function
estimate or a dimension-dependent fractional-moment bound.
-/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap
public section

private theorem uniform_walk_card (d N : ℕ) :
    (Fintype.card (WalkSteps d N) : ℝ) = (2 * (d : ℝ)) ^ N := by
  simp only [WalkSteps, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_comm (d : ℝ) 2]

/-- Counting the arbitrary finite suffix preserves a uniform prefix average. -/
private theorem average_uniform_walk_prefix {d M R : ℕ} (hd : 0 < d)
    (F : WalkSteps d M → ℝ) :
    (∑ u : WalkSteps d (M + R), F (fun j => u (Fin.castAdd R j))) /
      (2 * (d : ℝ)) ^ (M + R) =
        (∑ a : WalkSteps d M, F a) / (2 * (d : ℝ)) ^ M := by
  let e : WalkSteps d M × WalkSteps d R ≃ WalkSteps d (M + R) := Fin.appendEquiv M R
  have hs : (∑ u : WalkSteps d (M + R), F (fun j => u (Fin.castAdd R j))) =
      (∑ a : WalkSteps d M, F a) * (2 * (d : ℝ)) ^ R := by
    calc
      _ = ∑ pair : WalkSteps d M × WalkSteps d R,
          F (fun j => (e pair) (Fin.castAdd R j)) := (e.sum_comp _).symm
      _ = ∑ a : WalkSteps d M, ∑ _b : WalkSteps d R, F a := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro tail _
        change F (fun j => (Fin.append a tail) (Fin.castAdd R j)) = F a
        exact congrArg F (funext (fun j => Fin.append_left a tail j))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, uniform_walk_card]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
  rw [hs, pow_add]
  exact mul_div_mul_right _ _ (pow_ne_zero R (by positivity : (2 * (d : ℝ)) ≠ 0))

private theorem average_uniform_walk_prefix_le {d M N : ℕ} (hd : 0 < d)
    (hMN : M ≤ N) (F : WalkSteps d M → ℝ) :
    (∑ u : WalkSteps d N, F (fun j => u (Fin.castLE hMN j))) /
      (2 * (d : ℝ)) ^ N = (∑ a : WalkSteps d M, F a) / (2 * (d : ℝ)) ^ M := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le hMN
  exact average_uniform_walk_prefix hd F

/-- Reversing the sign of a nearest-neighbor step changes that step. -/
private theorem opposite_step_ne {d : ℕ} (a : Fin d × Bool) : (a.1, !a.2) ≠ a := by
  rcases a with ⟨i, b⟩
  intro h
  have h' : (!b) = b := congrArg Prod.snd h
  cases b <;> cases h'

theorem twoStepTiltPairFactor_eq_indicators {d : ℕ} (t : ℝ) (a b : Fin d × Bool) :
    walkPinningTwoStepTiltPairFactor t a b =
      1 + (if b = a then t else 0) - (if b = (a.1, !a.2) then t else 0) := by
  unfold walkPinningTwoStepTiltPairFactor
  by_cases hba : b = a
  · subst b
    simp only [ite_true, (opposite_step_ne a).symm, ite_false, sub_zero]
  · simp only [ite_eq_right hba]
    by_cases hbo : b = (a.1, !a.2)
    · simp only [ite_eq_left hbo, add_zero]
    · simp only [ite_eq_right hbo, add_zero, sub_zero]

theorem twoStepTiltPairFactor_sum {d : ℕ} (t : ℝ) (a : Fin d × Bool) :
    (∑ b : Fin d × Bool, walkPinningTwoStepTiltPairFactor t a b) = 2 * (d : ℝ) := by
  simp_rw [twoStepTiltPairFactor_eq_indicators]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private def disjointPairEquiv {α : Type*} (m : ℕ) :
    (Fin m → α × α) ≃ (Fin (m * 2) → α) where
  toFun f i := if i.val % 2 = 0 then (f ⟨i.val / 2, by omega⟩).1
    else (f ⟨i.val / 2, by omega⟩).2
  invFun s k := (s ⟨2 * k.val, by omega⟩, s ⟨2 * k.val + 1, by omega⟩)
  left_inv f := by
    funext k
    apply Prod.ext
    · change (if (2 * k.val) % 2 = 0 then _ else _) = _
      simp only [Nat.mul_mod_right, ite_true]
      congr 2
      apply Fin.ext
      dsimp only
      omega
    · change (if (2 * k.val + 1) % 2 = 0 then _ else _) = _
      rw [ite_eq_right (by omega : (2 * k.val + 1) % 2 ≠ 0)]
      congr 2
      apply Fin.ext
      dsimp only
      omega
  right_inv s := by
    funext i
    change (if i.val % 2 = 0 then s _ else s _) = s i
    split_ifs with hi
    · congr 1
      apply Fin.ext
      dsimp only
      omega
    · congr 1
      apply Fin.ext
      dsimp only
      omega

theorem sum_disjoint_pair_product {α : Type*} [Fintype α]
    (m : ℕ) (f : α → α → ℝ) :
    (∑ s : Fin (m * 2) → α,
      ∏ k : Fin m, f (s ⟨2 * k.val, by omega⟩) (s ⟨2 * k.val + 1, by omega⟩)) =
        (∑ a : α, ∑ b : α, f a b) ^ m := by
  let e := disjointPairEquiv (α := α) m
  have he (u : Fin m → α × α) (k : Fin m) :
      f ((e u) ⟨2 * k.val, by omega⟩) ((e u) ⟨2 * k.val + 1, by omega⟩) =
        f (u k).1 (u k).2 := by
    change f (if (2 * k.val) % 2 = 0 then _ else _)
      (if (2 * k.val + 1) % 2 = 0 then _ else _) = _
    rw [ite_eq_left (by omega : (2 * k.val) % 2 = 0),
      ite_eq_right (by omega : (2 * k.val + 1) % 2 ≠ 0)]
    congr 3 <;> apply Fin.ext <;> dsimp only <;> omega
  calc
    _ = ∑ u : Fin m → α × α, ∏ k : Fin m, f (u k).1 (u k).2 := by
      rw [← e.sum_comp]
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.prod_congr rfl (fun k _ => he u k)
    _ = ∏ _ : Fin m, ∑ a : α × α, f a.1 a.2 :=
      (Fintype.prod_sum (fun (_ : Fin m) (a : α × α) => f a.1 a.2)).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem twoStepTiltDensity_even_formula {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (m : ℕ)
    (s : WalkSteps d (m * 2)) :
    walkPinningTwoStepTiltDensity hd t ht0 htd s =
      ∏ k : Fin m, walkPinningTwoStepTiltPairFactor t
        (s ⟨2 * k.val, by omega⟩) (s ⟨2 * k.val + 1, by omega⟩) := by
  unfold walkPinningTwoStepTiltDensity
  let e : Fin m ≃ Fin (m * 2 / 2) := finCongr (by omega)
  rw [← e.prod_comp]
  exact Finset.prod_congr rfl (fun k _ => rfl)

theorem twoStepTiltDensity_odd_formula {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (m : ℕ)
    (s : WalkSteps d (m * 2 + 1)) :
    walkPinningTwoStepTiltDensity hd t ht0 htd s =
      ∏ k : Fin m, walkPinningTwoStepTiltPairFactor t
        (s ⟨2 * k.val, by omega⟩) (s ⟨2 * k.val + 1, by omega⟩) := by
  unfold walkPinningTwoStepTiltDensity
  let e : Fin m ≃ Fin ((m * 2 + 1) / 2) := finCongr (by omega)
  rw [← e.prod_comp]
  exact Finset.prod_congr rfl (fun k _ => rfl)

theorem twoStepTiltDensity_next_after_even {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (m : ℕ)
    (s : WalkSteps d (m * 2 + 1)) :
    walkPinningTwoStepTiltDensity hd t ht0 htd s =
      walkPinningTwoStepTiltDensity hd t ht0 htd
        (fun j : Fin (m * 2) => s (Fin.castLE (by omega : m * 2 ≤ m * 2 + 1) j)) := by
  rw [twoStepTiltDensity_odd_formula hd t ht0 htd m,
    twoStepTiltDensity_even_formula hd t ht0 htd m]
  rfl

theorem twoStepTiltDensity_next_after_odd {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (m : ℕ)
    (s : WalkSteps d ((m + 1) * 2)) :
    walkPinningTwoStepTiltDensity hd t ht0 htd s =
      walkPinningTwoStepTiltDensity hd t ht0 htd
        (fun j : Fin (m * 2 + 1) =>
          s (Fin.castLE (by omega : m * 2 + 1 ≤ (m + 1) * 2) j)) *
        walkPinningTwoStepTiltPairFactor t
          (s ⟨m * 2, by omega⟩) (s ⟨m * 2 + 1, by omega⟩) := by
  rw [twoStepTiltDensity_even_formula hd t ht0 htd (m + 1),
    twoStepTiltDensity_odd_formula hd t ht0 htd m, Fin.prod_univ_castSucc]
  apply congrArg₂ (fun x y : ℝ => x * y)
  · exact Finset.prod_congr rfl (fun k _ => rfl)
  · congr 2 <;> apply Fin.ext <;> dsimp only <;> simp only [Fin.val_last] <;> omega

theorem twoStepTiltMass_next_after_even {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (m : ℕ)
    (s : WalkSteps d (m * 2 + 1)) :
    walkPinningTwoStepTiltDensity hd t ht0 htd s / (2 * (d : ℝ)) ^ (m * 2 + 1) =
      (walkPinningTwoStepTiltDensity hd t ht0 htd
        (fun j : Fin (m * 2) => s (Fin.castLE (by omega : m * 2 ≤ m * 2 + 1) j)) /
          (2 * (d : ℝ)) ^ (m * 2)) * (2 * (d : ℝ))⁻¹ := by
  rw [twoStepTiltDensity_next_after_even hd t ht0 htd m]
  simp only [pow_succ, div_eq_mul_inv, mul_inv_rev]
  ring

theorem twoStepTiltMass_next_after_odd {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (m : ℕ)
    (s : WalkSteps d ((m + 1) * 2)) :
    walkPinningTwoStepTiltDensity hd t ht0 htd s / (2 * (d : ℝ)) ^ ((m + 1) * 2) =
      (walkPinningTwoStepTiltDensity hd t ht0 htd
        (fun j : Fin (m * 2 + 1) =>
          s (Fin.castLE (by omega : m * 2 + 1 ≤ (m + 1) * 2) j)) /
            (2 * (d : ℝ)) ^ (m * 2 + 1)) *
        (walkPinningTwoStepTiltPairFactor t
          (s ⟨m * 2, by omega⟩) (s ⟨m * 2 + 1, by omega⟩) / (2 * (d : ℝ))) := by
  rw [twoStepTiltDensity_next_after_odd hd t ht0 htd m]
  have hp : (2 * (d : ℝ)) ^ ((m + 1) * 2) =
      (2 * (d : ℝ)) ^ (m * 2 + 1) * (2 * (d : ℝ)) := by
    rw [show (m + 1) * 2 = (m * 2 + 1) + 1 by omega, pow_succ]
  rw [hp]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem twoStepTiltDensity_sum_even {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (m : ℕ) :
    (∑ s : WalkSteps d (m * 2), walkPinningTwoStepTiltDensity hd t ht0 htd s) =
      (2 * (d : ℝ)) ^ (m * 2) := by
  simp_rw [twoStepTiltDensity_even_formula hd t ht0 htd m]
  rw [sum_disjoint_pair_product]
  simp_rw [twoStepTiltPairFactor_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have he : (d : ℝ) * 2 * (2 * d) = (2 * (d : ℝ)) ^ 2 := by ring
  rw [he, ← pow_mul]
  congr 1
  omega

theorem twoStepTiltDensity_eq_even_prefix {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (s : WalkSteps d N) :
    walkPinningTwoStepTiltDensity hd t ht0 htd s =
      walkPinningTwoStepTiltDensity hd t ht0 htd
        (fun j : Fin (N / 2 * 2) => s (Fin.castLE (by omega : N / 2 * 2 ≤ N) j)) := by
  rw [twoStepTiltDensity_even_formula hd t ht0 htd (N / 2)]
  rfl

theorem twoStepTiltDensity_average_one {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    (∑ s : WalkSteps d N, walkPinningTwoStepTiltDensity hd t ht0 htd s) /
      (2 * (d : ℝ)) ^ N = 1 := by
  calc
    _ = (∑ s : WalkSteps d N, walkPinningTwoStepTiltDensity hd t ht0 htd
        (fun j : Fin (N / 2 * 2) => s (Fin.castLE (by omega : N / 2 * 2 ≤ N) j))) /
          (2 * (d : ℝ)) ^ N := by
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      exact twoStepTiltDensity_eq_even_prefix hd t ht0 htd s
    _ = (∑ u : WalkSteps d (N / 2 * 2), walkPinningTwoStepTiltDensity hd t ht0 htd u) /
        (2 * (d : ℝ)) ^ (N / 2 * 2) :=
      average_uniform_walk_prefix_le hd (by omega) _
    _ = 1 := by
      rw [twoStepTiltDensity_sum_even hd t ht0 htd]
      exact div_self (pow_ne_zero _ (by positivity))

theorem twoStepTiltPairFactor_pos {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (a b : Fin d × Bool) :
    0 < walkPinningTwoStepTiltPairFactor t a b := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD1 : (1 : ℝ) ≤ 2 * (d : ℝ) := by linarith only [hd1]
  have ht1 : t < 1 := htd.trans_le (inv_le_one_of_one_le₀ hD1)
  unfold walkPinningTwoStepTiltPairFactor
  split_ifs
  · exact add_pos_of_pos_of_nonneg zero_lt_one ht0
  · exact sub_pos.mpr ht1
  · exact zero_lt_one

theorem twoStepTiltDensity_pos {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (s : WalkSteps d N) :
    0 < walkPinningTwoStepTiltDensity hd t ht0 htd s := by
  unfold walkPinningTwoStepTiltDensity
  exact Finset.prod_pos (fun k _ => twoStepTiltPairFactor_pos hd t ht0 htd _ _)

theorem twoStepTiltExpectation_one {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    walkPinningTwoStepTiltExpectation (N := N) hd t ht0 htd (fun _ => 1) = 1 := by
  simp only [walkPinningTwoStepTiltExpectation, mul_one]
  exact twoStepTiltDensity_average_one hd t ht0 htd

theorem twoStepTiltPairFactor_zero {d : ℕ} (a b : Fin d × Bool) :
    walkPinningTwoStepTiltPairFactor 0 a b = 1 := by
  simp only [walkPinningTwoStepTiltPairFactor, add_zero, sub_zero, ite_self]

theorem twoStepTiltDensity_zero {d N : ℕ} (hd : 0 < d) (s : WalkSteps d N) :
    walkPinningTwoStepTiltDensity hd 0 (by norm_num) (by positivity) s = 1 := by
  simp only [walkPinningTwoStepTiltDensity, twoStepTiltPairFactor_zero, Finset.prod_const_one]

theorem twoStepTiltExpectation_zero {d N : ℕ} (hd : 0 < d) (F : WalkSteps d N → ℝ) :
    walkPinningTwoStepTiltExpectation hd 0 (by norm_num) (by positivity) F =
      (∑ s : WalkSteps d N, F s) / (2 * (d : ℝ)) ^ N := by
  simp only [walkPinningTwoStepTiltExpectation, twoStepTiltDensity_zero, one_mul]

end
end LeanPractice.PathOverlap
