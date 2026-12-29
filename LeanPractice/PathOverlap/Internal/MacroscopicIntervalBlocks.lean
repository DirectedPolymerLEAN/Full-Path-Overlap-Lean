module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite family of full equal-length time blocks. The short final remainder
is unused. Every sufficiently long interval contains one of the full blocks. -/

open Set
open scoped Classical

namespace LeanPractice.PathOverlap.Internal
public section

theorem exists_interval_block_scale {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, 0 < L ∧ 4 ≤ η * L := by
  obtain ⟨L, hL⟩ := exists_nat_ge (4 / η)
  have h : 4 ≤ η * (L : ℝ) := by
    calc
      4 = η * (4 / η) := by field_simp [ne_of_gt hη]
      _ ≤ η * L := mul_le_mul_of_nonneg_left hL hη.le
  refine ⟨L, ?_, h⟩
  by_contra hn
  have hz : L = 0 := by omega
  subst L
  norm_num at h

theorem exists_macroscopic_interval_blocks {η : ℝ} (hη : 0 < η)
    {L N : ℕ} (hL : 0 < L) (hscale : 4 ≤ η * L) (hN : 2 * L ≤ N) :
    ∃ B : Finset (ℕ × ℕ), B.card ≤ 2 * L ∧
      (∀ p ∈ B, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ N ∧
        (1 / (2 * (L : ℝ))) * N ≤ ((Finset.Icc p.1 p.2).card : ℝ)) ∧
      ∀ (i j : ℕ), 1 ≤ i → i ≤ j → j ≤ N →
        η * N ≤ ((Finset.Icc i j).card : ℝ) →
        ∃ p ∈ B, i ≤ p.1 ∧ p.2 ≤ j := by
  let m := N / L
  have hm : 0 < m := Nat.div_pos (by omega) hL
  have hfloor : m * L ≤ N := Nat.div_mul_le_self N L
  have hupper : N < (2 * L) * m := by
    calc
      N < L * (m + 1) := Nat.lt_mul_div_succ N hL
      _ ≤ L * (2 * m) := Nat.mul_le_mul_left L (by omega)
      _ = (2 * L) * m := by ring
  have hmreal : (1 / (2 * (L : ℝ))) * N ≤ m := by
    have hLR : (0 : ℝ) < 2 * L := by positivity
    have hNR : (N : ℝ) ≤ (2 * (L : ℝ)) * m := by exact_mod_cast hupper.le
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ hLR).2 (by simpa only [mul_comm] using hNR)
  let T := (Finset.range (2 * L)).filter (fun t => (t + 1) * m ≤ N)
  let f (t : ℕ) := (t * m + 1, (t + 1) * m)
  refine ⟨T.image f, ?_, ?_, ?_⟩
  · exact (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
  · intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    have hend := (Finset.mem_filter.mp ht).2
    have hcard : (Finset.Icc (f t).1 (f t).2).card = m := by
      simp only [f, Nat.card_Icc, Nat.add_mul, one_mul]
      omega
    dsimp only [f]
    refine ⟨by omega, ?_, hend, ?_⟩
    · simp only [Nat.add_mul, one_mul]
      omega
    · dsimp only [f] at hcard
      rw [hcard]
      exact hmreal
  · intro i j hi hij hj hlength
    have hlong : 4 * m ≤ (Finset.Icc i j).card := by
      have hR : (4 : ℝ) * m ≤ ((Finset.Icc i j).card : ℝ) := by
        calc
          (4 : ℝ) * m ≤ (η * L) * m := mul_le_mul_of_nonneg_right hscale (by positivity)
          _ = η * ((m : ℝ) * L) := by ring
          _ ≤ η * N := mul_le_mul_of_nonneg_left (by exact_mod_cast hfloor) hη.le
          _ ≤ _ := hlength
      exact_mod_cast hR
    let t := i / m + 1
    have hstart : i ≤ t * m + 1 := by
      have h := Nat.lt_mul_div_succ i hm
      dsimp only [t]
      simpa only [Nat.mul_comm] using h.le.trans (Nat.le_succ _)
    have hend : (t + 1) * m ≤ j := by
      have h := Nat.div_mul_le_self i m
      rw [Nat.card_Icc] at hlong
      dsimp only [t]
      simp only [Nat.add_mul, one_mul]
      omega
    have ht : t < 2 * L := by
      apply (Nat.mul_lt_mul_right hm).mp
      exact (Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self t) hm) (hend.trans hj)).trans hupper
    refine ⟨f t, Finset.mem_image.mpr ⟨t, ?_, rfl⟩, hstart, hend⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hend.trans hj⟩

end
end LeanPractice.PathOverlap.Internal
