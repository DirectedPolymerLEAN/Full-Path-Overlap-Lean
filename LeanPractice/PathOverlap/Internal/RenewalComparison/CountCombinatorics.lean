module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Lean.Elab.Tactic.Omega

/-! Finite positive-gap renewal counts, expressed by their literal partial sums. -/

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal.RenewalComparison
public section

@[expose] noncomputable def finite_gap_partial_sum {M : ℕ}
    (r : Fin M → ℕ+) (k : Fin M) : ℕ :=
  ∑ j : Fin M, if j.val ≤ k.val then (r j : ℕ) else 0

@[expose] noncomputable def finite_gap_count {M : ℕ}
    (r : Fin M → ℕ+) (h : ℕ) : ℕ :=
  (Finset.univ.filter (fun k : Fin M => finite_gap_partial_sum r k ≤ h)).card

theorem finite_gap_partial_sum_zero {M : ℕ} (r : Fin (M + 1) → ℕ+) :
    finite_gap_partial_sum r 0 = (r 0 : ℕ) := by
  simp [finite_gap_partial_sum]

theorem finite_gap_partial_sum_succ {M : ℕ} (r : Fin (M + 1) → ℕ+)
    (k : Fin M) :
    finite_gap_partial_sum r k.succ =
      (r 0 : ℕ) + finite_gap_partial_sum (Fin.tail r) k := by
  simp [finite_gap_partial_sum, Fin.sum_univ_succ, Fin.tail]

theorem finite_gap_partial_sum_lower :
    ∀ {M : ℕ} (r : Fin M → ℕ+) (k : Fin M),
      k.val + 1 ≤ finite_gap_partial_sum r k := by
  intro M
  induction M with
  | zero => intro r k; exact Fin.elim0 k
  | succ M ih =>
    intro r k
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [finite_gap_partial_sum_zero]
      exact (r 0).pos
    · rw [finite_gap_partial_sum_succ]
      have hi := ih (Fin.tail r) i
      have hr := (r 0).pos
      change i.val + 1 + 1 ≤ (r 0 : ℕ) + finite_gap_partial_sum (Fin.tail r) i
      omega

theorem finite_gap_count_eq_sum {M : ℕ} (r : Fin M → ℕ+) (h : ℕ) :
    finite_gap_count r h =
      ∑ k : Fin M, if finite_gap_partial_sum r k ≤ h then 1 else 0 := by
  rw [finite_gap_count, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem finite_gap_count_empty (r : Fin 0 → ℕ+) (h : ℕ) :
    finite_gap_count r h = 0 := by
  simp only [finite_gap_count, Finset.univ_eq_empty, Finset.filter_empty,
    Finset.card_empty]

theorem finite_gap_count_zero_horizon {M : ℕ} (r : Fin M → ℕ+) :
    finite_gap_count r 0 = 0 := by
  unfold finite_gap_count
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro k _ hk
  have hl := finite_gap_partial_sum_lower r k
  omega

theorem finite_gap_count_cons {M : ℕ} (x : ℕ+) (r : Fin M → ℕ+) (h : ℕ) :
    finite_gap_count (Fin.cons x r) h =
      if (x : ℕ) ≤ h then 1 + finite_gap_count r (h - (x : ℕ)) else 0 := by
  rw [finite_gap_count_eq_sum, Fin.sum_univ_succ]
  simp only [finite_gap_partial_sum_zero, finite_gap_partial_sum_succ,
    Fin.cons_zero, Fin.tail_cons]
  by_cases hx : (x : ℕ) ≤ h
  · rw [ite_eq_left hx, ite_eq_left hx, finite_gap_count_eq_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hiff : (x : ℕ) + finite_gap_partial_sum r k ≤ h ↔
        finite_gap_partial_sum r k ≤ h - (x : ℕ) := by omega
    simp only [hiff]
  · rw [ite_eq_right hx, ite_eq_right hx, zero_add]
    apply Finset.sum_eq_zero
    intro k _
    have hnot : ¬ (x : ℕ) + finite_gap_partial_sum r k ≤ h := by omega
    exact ite_eq_right hnot

theorem finite_gap_count_mono {M : ℕ} (r : Fin M → ℕ+)
    {h h' : ℕ} (hh : h ≤ h') : finite_gap_count r h ≤ finite_gap_count r h' := by
  unfold finite_gap_count
  apply Finset.card_le_card
  intro k hk
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ k, le_trans (Finset.mem_filter.mp hk).2 hh⟩

theorem finite_gap_count_le {M : ℕ} (r : Fin M → ℕ+) (h : ℕ) :
    finite_gap_count r h ≤ M := by
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)

end
end LeanPractice.PathOverlap.Internal.RenewalComparison
