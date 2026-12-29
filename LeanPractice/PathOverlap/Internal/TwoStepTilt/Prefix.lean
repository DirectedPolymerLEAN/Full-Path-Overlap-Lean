module

public import LeanPractice.PathOverlap.WalkPinningTwoStepTiltLaws
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal
public section

theorem twoStepTiltDensity_snoc_even {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (hN : N % 2 = 0) (s : WalkSteps d N) (a : Fin d × Bool) :
    walkPinningTwoStepTiltDensity hd t ht0 htd ((Fin.snoc s a : WalkSteps d (N + 1))) =
      walkPinningTwoStepTiltDensity hd t ht0 htd s := by
  unfold walkPinningTwoStepTiltDensity
  let e : Fin (N / 2) ≃ Fin ((N + 1) / 2) := finCongr (by omega)
  rw [← e.prod_comp]
  apply Finset.prod_congr rfl
  intro k _
  have hs (j : Fin N) : ((Fin.snoc s a : WalkSteps d (N + 1))) j.castSucc = s j := Fin.snoc_castSucc (α := fun _ : Fin (N + 1) => Fin d × Bool) a s j
  change walkPinningTwoStepTiltPairFactor t
    ((Fin.snoc s a : WalkSteps d (N + 1)) ⟨2 * k.val, _⟩) ((Fin.snoc s a : WalkSteps d (N + 1)) ⟨2 * k.val + 1, _⟩) = _
  rw [show (Fin.snoc s a : WalkSteps d (N + 1)) ⟨2 * k.val, _⟩ = s ⟨2 * k.val, by omega⟩ from hs ⟨2 * k.val, by omega⟩,
    show (Fin.snoc s a : WalkSteps d (N + 1)) ⟨2 * k.val + 1, _⟩ = s ⟨2 * k.val + 1, by omega⟩ from hs ⟨2 * k.val + 1, by omega⟩]

theorem twoStepTiltDensity_snoc_odd {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (hN : N % 2 = 1) (s : WalkSteps d N) (a : Fin d × Bool) :
    walkPinningTwoStepTiltDensity hd t ht0 htd ((Fin.snoc s a : WalkSteps d (N + 1))) =
      walkPinningTwoStepTiltDensity hd t ht0 htd s *
        walkPinningTwoStepTiltPairFactor t (s ⟨N - 1, by omega⟩) a := by
  unfold walkPinningTwoStepTiltDensity
  let e : Fin (N / 2 + 1) ≃ Fin ((N + 1) / 2) := finCongr (by omega)
  rw [← e.prod_comp, Fin.prod_univ_castSucc]
  apply congrArg₂ (fun x y : ℝ => x * y)
  · apply Finset.prod_congr rfl
    intro k _
    have hs (j : Fin N) : ((Fin.snoc s a : WalkSteps d (N + 1))) j.castSucc = s j := Fin.snoc_castSucc (α := fun _ : Fin (N + 1) => Fin d × Bool) a s j
    change walkPinningTwoStepTiltPairFactor t
      ((Fin.snoc s a : WalkSteps d (N + 1)) ⟨2 * k.val, _⟩) ((Fin.snoc s a : WalkSteps d (N + 1)) ⟨2 * k.val + 1, _⟩) = _
    rw [show (Fin.snoc s a : WalkSteps d (N + 1)) ⟨2 * k.val, _⟩ = s ⟨2 * k.val, by omega⟩ from hs ⟨2 * k.val, by omega⟩,
      show (Fin.snoc s a : WalkSteps d (N + 1)) ⟨2 * k.val + 1, _⟩ = s ⟨2 * k.val + 1, by omega⟩ from hs ⟨2 * k.val + 1, by omega⟩]
  · change walkPinningTwoStepTiltPairFactor t
      ((Fin.snoc s a : WalkSteps d (N + 1)) ⟨2 * (N / 2), _⟩) ((Fin.snoc s a : WalkSteps d (N + 1)) ⟨2 * (N / 2) + 1, _⟩) = _
    have hfirst : (⟨2 * (N / 2), by omega⟩ : Fin (N + 1)) =
        (⟨N - 1, by omega⟩ : Fin N).castSucc := by apply Fin.ext; change 2 * (N / 2) = N - 1; omega
    have hlast : (⟨2 * (N / 2) + 1, by omega⟩ : Fin (N + 1)) = Fin.last N :=
      by apply Fin.ext; change 2 * (N / 2) + 1 = N; omega
    rw [hfirst, hlast, Fin.snoc_castSucc, Fin.snoc_last]

theorem twoStepTiltDensity_snoc_sum {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (s : WalkSteps d N) :
    (∑ a : Fin d × Bool, walkPinningTwoStepTiltDensity hd t ht0 htd ((Fin.snoc s a : WalkSteps d (N + 1)))) =
      (2 * (d : ℝ)) * walkPinningTwoStepTiltDensity hd t ht0 htd s := by
  by_cases hN : N % 2 = 0
  · simp only [twoStepTiltDensity_snoc_even hd t ht0 htd hN, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · have hN1 : N % 2 = 1 := by omega
    simp only [twoStepTiltDensity_snoc_odd hd t ht0 htd hN1, ← Finset.mul_sum,
      twoStepTiltPairFactor_sum]
    ring

theorem twoStepTiltExpectation_prefix_succ {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (F : WalkSteps d N → ℝ) :
    walkPinningTwoStepTiltExpectation hd t ht0 htd
      (fun s : WalkSteps d (N + 1) => F (fun j => s j.castSucc)) =
      walkPinningTwoStepTiltExpectation hd t ht0 htd F := by
  let e : (Fin d × Bool) × WalkSteps d N ≃ WalkSteps d (N + 1) :=
    Fin.snocEquiv (fun _ : Fin (N + 1) => Fin d × Bool)
  have hs :
      (∑ s : WalkSteps d (N + 1), walkPinningTwoStepTiltDensity hd t ht0 htd s *
        F (fun j => s j.castSucc)) =
      (2 * (d : ℝ)) * (∑ s : WalkSteps d N, walkPinningTwoStepTiltDensity hd t ht0 htd s * F s) := by
    calc
      _ = ∑ p : (Fin d × Bool) × WalkSteps d N,
          walkPinningTwoStepTiltDensity hd t ht0 htd (e p) *
            F (fun j => (e p) j.castSucc) := (e.sum_comp _).symm
      _ = ∑ a : Fin d × Bool, ∑ s : WalkSteps d N,
          walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.snoc s a) * F s := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro s _
        change walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.snoc s a) *
          F (fun j => (Fin.snoc s a : WalkSteps d (N + 1)) j.castSucc) = _
        simp only [Fin.snoc_castSucc]
      _ = ∑ s : WalkSteps d N, ∑ a : Fin d × Bool,
          walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.snoc s a) * F s := Finset.sum_comm
      _ = _ := by
        simp only [← Finset.sum_mul, twoStepTiltDensity_snoc_sum, mul_assoc, ← Finset.mul_sum]
  unfold walkPinningTwoStepTiltExpectation
  rw [hs, pow_succ]
  have hm : (2 * (d : ℝ)) ≠ 0 := by positivity
  rw [mul_comm (2 * (d : ℝ)) _, mul_div_mul_right _ _ hm]

theorem twoStepTiltExpectation_prefix_le {d M N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (hMN : M ≤ N) (F : WalkSteps d M → ℝ) :
    walkPinningTwoStepTiltExpectation hd t ht0 htd
      (fun s : WalkSteps d N => F (fun j => s (Fin.castLE hMN j))) =
      walkPinningTwoStepTiltExpectation hd t ht0 htd F := by
  induction N, hMN using Nat.le_induction with
  | base => rfl
  | succ N hMN ih =>
    let G (s : WalkSteps d N) : ℝ := F (fun j => s (Fin.castLE hMN j))
    have hp := twoStepTiltExpectation_prefix_succ hd t ht0 htd G
    exact hp.trans ih

theorem twoStepTiltDensity_append_even {d M R : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (hM : M % 2 = 0) (a : WalkSteps d M) (b : WalkSteps d R) :
    walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.append a b) =
      walkPinningTwoStepTiltDensity hd t ht0 htd a *
        walkPinningTwoStepTiltDensity hd t ht0 htd b := by
  unfold walkPinningTwoStepTiltDensity
  let e : Fin (M / 2 + R / 2) ≃ Fin ((M + R) / 2) := finCongr (by omega)
  rw [← e.prod_comp, Fin.prod_univ_add]
  apply congrArg₂ (fun x y : ℝ => x * y)
  · apply Finset.prod_congr rfl
    intro k _
    change walkPinningTwoStepTiltPairFactor t
      (Fin.append a b ⟨2 * k.val, _⟩) (Fin.append a b ⟨2 * k.val + 1, _⟩) = _
    rw [show (⟨2 * k.val, by omega⟩ : Fin (M + R)) =
          Fin.castAdd R (⟨2 * k.val, by omega⟩ : Fin M) from Fin.ext rfl,
      show (⟨2 * k.val + 1, by omega⟩ : Fin (M + R)) =
          Fin.castAdd R (⟨2 * k.val + 1, by omega⟩ : Fin M) from Fin.ext rfl,
      Fin.append_left, Fin.append_left]
  · apply Finset.prod_congr rfl
    intro k _
    change walkPinningTwoStepTiltPairFactor t
      (Fin.append a b ⟨2 * (M / 2 + k.val), _⟩)
      (Fin.append a b ⟨2 * (M / 2 + k.val) + 1, _⟩) = _
    rw [show (⟨2 * (M / 2 + k.val), by omega⟩ : Fin (M + R)) =
          Fin.natAdd M (⟨2 * k.val, by omega⟩ : Fin R) from
            (by apply Fin.ext; change 2 * (M / 2 + k.val) = M + 2 * k.val; omega),
      show (⟨2 * (M / 2 + k.val) + 1, by omega⟩ : Fin (M + R)) =
          Fin.natAdd M (⟨2 * k.val + 1, by omega⟩ : Fin R) from
            (by apply Fin.ext; change 2 * (M / 2 + k.val) + 1 = M + (2 * k.val + 1); omega),
      Fin.append_right, Fin.append_right]

theorem twoStepTiltDensity_append_odd {d M R : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (hM : M % 2 = 1) (a : WalkSteps d M) (b : WalkSteps d R) :
    walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.append a b) =
      walkPinningTwoStepTiltDensity hd t ht0 htd a *
        walkPinningTwoStepTiltDensity hd t ht0 htd (Fin.cons (a ⟨M - 1, by omega⟩) b) := by
  have hsuffix (j : Fin (R + 1)) :
      (Fin.append a b) ⟨M - 1 + j.val, by omega⟩ =
        (Fin.cons (a ⟨M - 1, by omega⟩) b : WalkSteps d (R + 1)) j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · change (Fin.append a b) ⟨M - 1 + 0, _⟩ = a ⟨M - 1, _⟩
      exact Fin.append_left a b ⟨M - 1, by omega⟩
    · change (Fin.append a b) ⟨M - 1 + (k.val + 1), _⟩ = b k
      rw [show (⟨M - 1 + (k.val + 1), by omega⟩ : Fin (M + R)) = Fin.natAdd M k from
        (by apply Fin.ext; change M - 1 + (k.val + 1) = M + k.val; omega)]
      exact Fin.append_right a b k
  unfold walkPinningTwoStepTiltDensity
  let e : Fin (M / 2 + (R + 1) / 2) ≃ Fin ((M + R) / 2) := finCongr (by omega)
  rw [← e.prod_comp, Fin.prod_univ_add]
  apply congrArg₂ (fun x y : ℝ => x * y)
  · apply Finset.prod_congr rfl
    intro k _
    change walkPinningTwoStepTiltPairFactor t
      (Fin.append a b ⟨2 * k.val, _⟩) (Fin.append a b ⟨2 * k.val + 1, _⟩) = _
    rw [show (⟨2 * k.val, by omega⟩ : Fin (M + R)) =
          Fin.castAdd R (⟨2 * k.val, by omega⟩ : Fin M) from Fin.ext rfl,
      show (⟨2 * k.val + 1, by omega⟩ : Fin (M + R)) =
          Fin.castAdd R (⟨2 * k.val + 1, by omega⟩ : Fin M) from Fin.ext rfl,
      Fin.append_left, Fin.append_left]
  · apply Finset.prod_congr rfl
    intro k _
    change walkPinningTwoStepTiltPairFactor t
      (Fin.append a b ⟨2 * (M / 2 + k.val), _⟩)
      (Fin.append a b ⟨2 * (M / 2 + k.val) + 1, _⟩) = _
    rw [show (⟨2 * (M / 2 + k.val), by omega⟩ : Fin (M + R)) =
          (⟨M - 1 + (⟨2 * k.val, by omega⟩ : Fin (R + 1)).val, by omega⟩) from
            (by apply Fin.ext; change 2 * (M / 2 + k.val) = M - 1 + 2 * k.val; omega),
      show (⟨2 * (M / 2 + k.val) + 1, by omega⟩ : Fin (M + R)) =
          (⟨M - 1 + (⟨2 * k.val + 1, by omega⟩ : Fin (R + 1)).val, by omega⟩) from
            (by apply Fin.ext; change 2 * (M / 2 + k.val) + 1 = M - 1 + (2 * k.val + 1); omega),
      hsuffix, hsuffix]

end
end LeanPractice.PathOverlap.Internal
