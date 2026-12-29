module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! Choice of scales in the deduction of the short-block bound (A.6) from (A.7).

Mathlib's interval between successive powers replaces an explicit floor
construction. Its strict upper endpoint also handles exact powers.
`isLittleO_log_rpow_atTop` absorbs the factor from the union over time.
-/

open Filter
namespace LeanPractice.PathOverlap.Internal
public section

theorem exists_geometric_level_with_log_bound (v u : ℝ) (hv : 1 < v) (hu : v ≤ u) :
    ∃ k : ℕ+, u < v ^ k.val ∧ v ^ k.val ≤ v * u ∧
      (k.val : ℝ) * Real.log v ≤ 2 * Real.log u := by
  have hv0 : 0 < v := zero_lt_one.trans hv
  obtain ⟨n, hn, hnu⟩ := exists_nat_pow_near (hv.le.trans hu) hv
  have hlog : (n : ℝ) * Real.log v ≤ Real.log u := by
    have h := Real.log_le_log (pow_pos hv0 n) hn
    rw [Real.log_pow] at h
    exact h
  have hlogs : Real.log v ≤ Real.log u := Real.log_le_log hv0 hu
  refine ⟨⟨n + 1, Nat.succ_pos n⟩, hnu, ?_, ?_⟩
  · change v ^ (n + 1) ≤ v * u
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right hn hv0.le).trans_eq (mul_comm u v)
  · change ((n + 1 : ℕ) : ℝ) * Real.log v ≤ 2 * Real.log u
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [hlog, hlogs]

theorem rpow_geometric_level_lower_bound (v u q : ℝ) (n : ℕ)
    (hv : 0 < v) (hu : 0 < u) (hq : 0 ≤ q) (hn : v ^ n ≤ v * u) :
    Real.rpow v (-q) * Real.rpow u (-q) ≤ Real.rpow v (-(n : ℝ) * q) := by
  calc
    _ = Real.rpow (v * u) (-q) := (Real.mul_rpow hv.le hu.le).symm
    _ ≤ Real.rpow (v ^ n) (-q) :=
      Real.rpow_le_rpow_of_nonpos (pow_pos hv n) hn (neg_nonpos.mpr hq)
    _ = _ := by
      change (v ^ n) ^ (-q) = v ^ (-(n : ℝ) * q)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]
      congr 1
      ring

theorem exists_short_block_scales (ρ v : ℝ) (L : ℕ+) (hρ : 0 < ρ) (hv : 1 < v) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, v ≤ U₀ ∧ 1 < U₀ ∧
      ∀ u : ℝ, U₀ ≤ u → ∃ k : ℕ+,
        u < v ^ k.val ∧
        ((k.val * L.val : ℕ) : ℝ) ≤ C * Real.log u ∧
        Real.rpow u (-1 - ρ) ≤
          Real.rpow v (-(k.val : ℝ) * (1 + ρ / 2)) / ((k.val : ℝ) * (L.val : ℝ)) := by
  let q : ℝ := 1 + ρ / 2
  let C : ℝ := 2 * (L.val : ℝ) / Real.log v
  let A : ℝ := Real.rpow v (-q)
  have hv0 : 0 < v := zero_lt_one.trans hv
  have hlogv : 0 < Real.log v := Real.log_pos hv
  have hL : (0 : ℝ) < (L.val : ℝ) := by exact_mod_cast L.property
  have hC : 0 < C := div_pos (mul_pos (by norm_num) hL) hlogv
  have hA : 0 < A := Real.rpow_pos_of_pos hv0 (-q)
  have hq : 0 ≤ q := by dsimp only [q]; linarith only [hρ]
  have hsmall : ∀ᶠ u : ℝ in atTop,
      ‖Real.log u‖ ≤ (A / C) * ‖Real.rpow u (ρ / 2)‖ :=
    by
      simpa only [Real.rpow_eq_pow] using
        (isLittleO_log_rpow_atTop (half_pos hρ)).bound (div_pos hA hC)
  obtain ⟨R, hR⟩ := eventually_atTop.1 hsmall
  refine ⟨C, hC, max v R, le_max_left _ _, hv.trans_le (le_max_left _ _), ?_⟩
  intro u hu
  have hvu : v ≤ u := (le_max_left v R).trans hu
  have hu1 : 1 < u := hv.trans_le hvu
  have hu0 : 0 < u := zero_lt_one.trans hu1
  obtain ⟨k, hklt, hkup, hklog⟩ := exists_geometric_level_with_log_bound v u hv hvu
  have hkn : (k.val : ℝ) ≤ (2 * Real.log u) / Real.log v :=
    (le_div_iff₀ hlogv).2 hklog
  have htime : (k.val : ℝ) * (L.val : ℝ) ≤ C * Real.log u := by
    calc
      _ ≤ ((2 * Real.log u) / Real.log v) * (L.val : ℝ) :=
        mul_le_mul_of_nonneg_right hkn hL.le
      _ = _ := by dsimp only [C]; ring
  have hlogsmall : Real.log u ≤ (A / C) * Real.rpow u (ρ / 2) := by
    have h := hR u ((le_max_right v R).trans hu)
    have hp : 0 ≤ Real.rpow u (ρ / 2) := Real.rpow_nonneg hu0.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_pos hu1).le,
      Real.norm_eq_abs, abs_of_nonneg hp] at h
    exact h
  have habsorb : C * Real.log u ≤ A * Real.rpow u (ρ / 2) := by
    calc
      _ ≤ C * ((A / C) * Real.rpow u (ρ / 2)) :=
        mul_le_mul_of_nonneg_left hlogsmall hC.le
      _ = _ := by field_simp
  have hdenom : (0 : ℝ) < (k.val : ℝ) * (L.val : ℝ) :=
    mul_pos (Nat.cast_pos.mpr k.property) hL
  refine ⟨k, hklt, ?_, ?_⟩
  · simpa only [Nat.cast_mul] using htime
  · apply (le_div_iff₀ hdenom).2
    calc
      _ ≤ Real.rpow u (-1 - ρ) * (A * Real.rpow u (ρ / 2)) :=
        mul_le_mul_of_nonneg_left (htime.trans habsorb) (Real.rpow_nonneg hu0.le _)
      _ = A * Real.rpow u (-q) := by
        have he : (-1 - ρ) + ρ / 2 = -q := by dsimp only [q]; ring
        calc
          _ = A * (Real.rpow u (-1 - ρ) * Real.rpow u (ρ / 2)) := by ring
          _ = A * Real.rpow u ((-1 - ρ) + ρ / 2) := by
            simp only [Real.rpow_eq_pow, Real.rpow_add hu0]
          _ = _ := by rw [he]
      _ ≤ _ := rpow_geometric_level_lower_bound v u q k.val hv0 hu0 hq hkup

end
end LeanPractice.PathOverlap.Internal
