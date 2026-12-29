module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.DefectScalars
import Mathlib.Tactic

/-! Pointwise lower estimates for the mass removed by the square-root tilt. -/

namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- A weighted inverse-three-halves lower estimate supplies a harmonic reward
once the physical gap is at least four. -/
theorem weighted_gap_reward_lower (K D : ℝ) (hK : 0 ≤ K) (hD : 0 < D)
    (g : ℕ) (hg : 4 ≤ g)
    (hweighted : 1 ≤ D * K * (((g : ℝ) + 1) * Real.sqrt ((g : ℝ) + 1))) :
    (1 / (8 * D)) * (g : ℝ)⁻¹ ≤ K * (Real.sqrt (g : ℝ) - 1) := by
  have hg4 : (4 : ℝ) ≤ g := Nat.cast_le.mpr hg
  have hgr : (0 : ℝ) < g := by linarith only [hg4]
  have hroot2 : 2 ≤ Real.sqrt (g : ℝ) := by
    have h := Real.sqrt_le_sqrt hg4
    norm_num at h
    exact h
  have hplus : (g : ℝ) + 1 ≤ 2 * (g : ℝ) := by linarith only [hg4]
  have hrootplus : Real.sqrt ((g : ℝ) + 1) ≤ 2 * Real.sqrt (g : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hgr.le]
    nlinarith only [hg4]
  have hfirst : 1 ≤ 4 * D * K * (g : ℝ) * Real.sqrt (g : ℝ) := by
    calc
      1 ≤ D * K * (((g : ℝ) + 1) * Real.sqrt ((g : ℝ) + 1)) := hweighted
      _ ≤ D * K * ((2 * (g : ℝ)) * (2 * Real.sqrt (g : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hplus hrootplus (Real.sqrt_nonneg _) (by positivity))
          (mul_nonneg hD.le hK)
      _ = _ := by ring
  have hreward : Real.sqrt (g : ℝ) ≤ 2 * (Real.sqrt (g : ℝ) - 1) := by
    linarith only [hroot2]
  have hfinal : 1 ≤ (K * (Real.sqrt (g : ℝ) - 1)) * (8 * D * (g : ℝ)) := by
    calc
      1 ≤ 4 * D * K * (g : ℝ) * Real.sqrt (g : ℝ) := hfirst
      _ ≤ (4 * D * K * (g : ℝ)) * (2 * (Real.sqrt (g : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hreward (by positivity)
      _ = _ := by ring
  calc
    (1 / (8 * D)) * (g : ℝ)⁻¹ = 1 / (8 * D * (g : ℝ)) := by
      field_simp [hD.ne', hgr.ne']
    _ ≤ _ := (div_le_iff₀ (by positivity : 0 < 8 * D * (g : ℝ))).mpr hfinal

/-- The small-argument exponential estimate turns the same reward into removed
kernel mass; its coefficient depends on D, before the tilt a and gap g. -/
theorem weighted_gap_defect_lower (K D a : ℝ) (hK : 0 ≤ K) (hD : 0 < D)
    (ha : 0 ≤ a) (g : ℕ) (hg : 4 ≤ g)
    (hweighted : 1 ≤ D * K * (((g : ℝ) + 1) * Real.sqrt ((g : ℝ) + 1)))
    (hsmall : a * (Real.sqrt (g : ℝ) - 1) ≤ 1) :
    (a / (16 * D)) * (g : ℝ)⁻¹ ≤
      K * (1 - Real.exp (-a * (Real.sqrt (g : ℝ) - 1))) := by
  have hg1 : (1 : ℝ) ≤ g := Nat.one_le_cast.mpr (by omega)
  have hreward : 0 ≤ Real.sqrt (g : ℝ) - 1 :=
    sub_nonneg.mpr (Real.one_le_sqrt.mpr hg1)
  have he := half_le_one_sub_exp_neg (a * (Real.sqrt (g : ℝ) - 1))
    (mul_nonneg ha hreward) hsmall
  have hreward_lower := weighted_gap_reward_lower K D hK hD g hg hweighted
  calc
    (a / (16 * D)) * (g : ℝ)⁻¹ =
        (a / 2) * ((1 / (8 * D)) * (g : ℝ)⁻¹) := by
      field_simp [hD.ne']
      ring
    _ ≤ (a / 2) * (K * (Real.sqrt (g : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hreward_lower (by positivity)
    _ = K * (a * (Real.sqrt (g : ℝ) - 1) / 2) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left he hK
      simpa only [neg_mul] using h

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
