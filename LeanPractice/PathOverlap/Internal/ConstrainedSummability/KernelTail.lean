module

public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Positive-integer power tails

The integral comparison keeps its lower endpoint strictly positive. This is the
scalar tail bound used to control the mass of the constrained recurrence kernel.
-/

open MeasureTheory Set
open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

/-- A positive-integer power tail has the usual integral-test bound. -/
theorem shifted_power_tail_bound (p : ℝ) (hp : 1 < p) (s : ℕ+) :
    Summable (fun n : ℕ => Real.rpow ((n + (s : ℕ) : ℕ) : ℝ) (-p)) ∧
      (∑' n : ℕ, Real.rpow ((n + (s : ℕ) : ℕ) : ℝ) (-p)) ≤
        (1 + (p - 1)⁻¹) * Real.rpow (s : ℝ) (1 - p) := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr s.pos
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr s.pos
  have hpneg : -p < -1 := neg_lt_neg hp
  have hsummable : Summable (fun n : ℕ => Real.rpow (n : ℝ) (-p)) :=
    Real.summable_nat_rpow.mpr hpneg
  have hshift : Summable (fun n : ℕ => Real.rpow ((n + (s : ℕ) : ℕ) : ℝ) (-p)) :=
    (summable_nat_add_iff (s : ℕ)).mpr hsummable
  refine ⟨hshift, ?_⟩
  have hanti : AntitoneOn (fun x : ℝ => Real.rpow x (-p)) (Ici (s : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hs.trans_le hx) hxy (by linarith only [hp])
  have hint : IntegrableOn (fun x : ℝ => Real.rpow x (-p)) (Ioi (s : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hpneg hs
  have htail := hanti.tsum_comp_add_le_integral (s : ℕ) hint
    (fun x hx => Real.rpow_nonneg (le_of_lt (hs.trans hx)) (-p))
  have hintegral : (∫ x : ℝ in Ioi (s : ℝ), Real.rpow x (-p)) =
      Real.rpow (s : ℝ) (1 - p) / (p - 1) := by
    have hi : (∫ x : ℝ in Ioi (s : ℝ), Real.rpow x (-p)) =
        -Real.rpow (s : ℝ) (-p + 1) / (-p + 1) := by
      simpa only [← Real.rpow_eq_pow] using integral_Ioi_rpow_of_lt hpneg hs
    rw [hi]
    have he : -p + 1 = 1 - p := by ring
    rw [he]
    have hd : (1 - p) = -(p - 1) := by ring
    generalize Real.rpow (s : ℝ) (1 - p) = u
    rw [hd, neg_div_neg_eq]
  have hfirst : Real.rpow (s : ℝ) (-p) ≤ Real.rpow (s : ℝ) (1 - p) :=
    Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  calc
    (∑' n : ℕ, Real.rpow ((n + (s : ℕ) : ℕ) : ℝ) (-p)) =
        Real.rpow (s : ℝ) (-p) +
          ∑' n : ℕ, Real.rpow ((n + 1 + (s : ℕ) : ℕ) : ℝ) (-p) := by
      simpa only [Nat.zero_add] using hshift.tsum_eq_zero_add
    _ ≤ Real.rpow (s : ℝ) (-p) +
        ∫ x : ℝ in Ioi (s : ℝ), Real.rpow x (-p) := by
      apply add_le_add le_rfl
      simpa only [Nat.add_right_comm] using htail
    _ = Real.rpow (s : ℝ) (-p) + Real.rpow (s : ℝ) (1 - p) / (p - 1) := by
      rw [hintegral]
    _ ≤ Real.rpow (s : ℝ) (1 - p) + Real.rpow (s : ℝ) (1 - p) / (p - 1) :=
      add_le_add hfirst le_rfl
    _ = (1 + (p - 1)⁻¹) * Real.rpow (s : ℝ) (1 - p) := by
      rw [div_eq_mul_inv]
      ring

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
