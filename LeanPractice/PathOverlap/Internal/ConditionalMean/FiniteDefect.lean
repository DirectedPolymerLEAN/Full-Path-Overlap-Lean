module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.DefectTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# A finite harmonic lower bound for the tilt defect

Here coefficient K n is the mass of physical gap n+1. The mass-one identity
and summability are used before subtracting infinite sums. The bound is a
finite calculation over gaps 4,...,L and never sums unknown renewal masses.
-/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- The constant depends on the fixed weighted gap bound, before the tilt and
horizon. The small-argument condition is discharged at the chosen logarithmic tilt. -/
theorem tilt_defect_ge_log_partial_sum (K : ℕ → ℝ)
    (hK : ∀ n, 0 ≤ K n) (hKs : Summable K) (hKm : (∑' n, K n) = 1)
    (D : ℝ) (hD : 0 < D)
    (hlower : ∀ n : ℕ,
      1 ≤ D * K n * (((n : ℝ) + 2) * Real.sqrt ((n : ℝ) + 2)))
    (a : ℝ) (ha : 0 ≤ a) (L : ℕ) (hL : 3 ≤ L)
    (hlog : 4 ≤ Real.log (L : ℝ)) (hsmall : a * Real.sqrt (L : ℝ) ≤ 1) :
    (a / (32 * D)) * Real.log (L : ℝ) ≤
      1 - ∑' n : ℕ, K n * Real.exp (-a * (Real.sqrt ((n : ℝ) + 1) - 1)) := by
  let q : ℕ → ℝ := fun n => K n * Real.exp (-a * (Real.sqrt ((n : ℝ) + 1) - 1))
  let f : ℕ → ℝ := fun n => K n - q n
  have hreward (n : ℕ) : 0 ≤ Real.sqrt ((n : ℝ) + 1) - 1 :=
    sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
  have hq (n : ℕ) : 0 ≤ q n := mul_nonneg (hK n) (Real.exp_pos _).le
  have hqle (n : ℕ) : q n ≤ K n := by
    have h := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (hreward n))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (hK n)
  have hqs : Summable q := hKs.of_nonneg_of_le hq hqle
  have hf (n : ℕ) : 0 ≤ f n := sub_nonneg.mpr (hqle n)
  have hfs : Summable f := hKs.sub hqs
  have hdelta : (∑' n, f n) = 1 - ∑' n, q n := by
    have h := (hKs.hasSum.sub hqs.hasSum).tsum_eq
    simpa only [hKm] using h
  have hterm (j : ℕ) (hj : j ∈ Finset.Ico 3 L) :
      (a / (16 * D)) * ((j : ℝ) + 1)⁻¹ ≤ f j := by
    have hj3 := (Finset.mem_Ico.mp hj).1
    have hjL := (Finset.mem_Ico.mp hj).2
    have hgapL : ((j + 1 : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (by omega)
    have hgaproot : Real.sqrt ((j + 1 : ℕ) : ℝ) - 1 ≤ Real.sqrt (L : ℝ) :=
      (sub_le_self _ (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.sqrt_le_sqrt hgapL)
    have harg : a * (Real.sqrt ((j + 1 : ℕ) : ℝ) - 1) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hgaproot ha).trans hsmall
    have hw : 1 ≤ D * K j *
        ((((j + 1 : ℕ) : ℝ) + 1) * Real.sqrt (((j + 1 : ℕ) : ℝ) + 1)) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hlower j
    have h := weighted_gap_defect_lower (K j) D a (hK j) hD ha (j + 1) (by omega) hw harg
    simp only [Nat.cast_add, Nat.cast_one] at h
    calc
      (a / (16 * D)) * ((j : ℝ) + 1)⁻¹ ≤
          K j * (1 - Real.exp (-a * (Real.sqrt ((j : ℝ) + 1) - 1))) := h
      _ = f j := by dsimp only [f, q]; ring
  change _ ≤ 1 - ∑' n, q n
  rw [← hdelta]
  calc
    (a / (32 * D)) * Real.log (L : ℝ) =
        (a / (16 * D)) * (Real.log (L : ℝ) / 2) := by
      field_simp [hD.ne']
      ring
    _ ≤ (a / (16 * D)) * (∑ j ∈ Finset.Ico 3 L, ((j : ℝ) + 1)⁻¹) :=
      mul_le_mul_of_nonneg_left (harmonic_tail_ge_half_log L hL hlog) (by positivity)
    _ = ∑ j ∈ Finset.Ico 3 L, (a / (16 * D)) * ((j : ℝ) + 1)⁻¹ := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Finset.Ico 3 L, f j := Finset.sum_le_sum hterm
    _ ≤ ∑' n, f n := hfs.sum_le_tsum _ (fun n _ => hf n)

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
