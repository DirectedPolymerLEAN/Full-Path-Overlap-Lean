module

public import LeanPractice.PathOverlap.Internal.SimpleWalkHeatKernelUpper
public import LeanPractice.PathOverlap.Internal.ConditionalMean.GapBounds
import Mathlib.Tactic

/-! Actual pointwise crossing-ratio removal for the periodic simple walk.
The constant precedes every positive time and every spatial endpoint. -/
open LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal.ConditionalMean
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

/-- The old positive-time transition bound and collision lower bound suffice.
The conservative factor256 is not asserted to be sharp. -/
theorem exists_uniform_crossing_ratio_bound :
    ∃ Ctr : ℝ,0<Ctr ∧ ∀ n : ℕ,0<n → ∀ x : LatticeSite 3,
      simpleWalkTransitionProbability (by decide : 0<3) n x /
        walkCollisionProbability (by decide : 0<3) n ≤ Ctr := by
  obtain ⟨C,hC,hupper⟩ := simple_walk_transition_probability_upper (by decide : 0<3)
  refine ⟨256*C,by positivity,?_⟩
  intro n hn x
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have hq : 0<walkCollisionProbability (by decide : 0<3) n :=
    walkCollisionProbability_pos (by decide) n
  have hs : Real.sqrt ((n:ℝ)+1)≤2*Real.sqrt (n:ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [hn1,Real.sq_sqrt hnR.le]
  have hscale : ((n:ℝ)+1)*Real.sqrt ((n:ℝ)+1) ≤
      4*((n:ℝ)*Real.sqrt (n:ℝ)) := by
    calc
      _ ≤ (2*(n:ℝ))*(2*Real.sqrt (n:ℝ)) :=
        mul_le_mul (by linarith only [hn1]) hs (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hlow := three_dimensional_collision_lower_weighted n
  have hmul := mul_le_mul_of_nonneg_left hscale
    (by positivity : 0≤64*walkCollisionProbability (by decide : 0<3) n)
  have hinv : Real.rpow (n:ℝ) (-(3/2:ℝ)) ≤
      256*walkCollisionProbability (by decide : 0<3) n := by
    rw [rpow_neg_three_halves_eq _ hnR]
    rw [←one_div]
    apply (div_le_iff₀ (mul_pos hnR (Real.sqrt_pos.mpr hnR))).mpr
    nlinarith only [hlow,hmul]
  have hp : simpleWalkTransitionProbability (by decide : 0<3) n x ≤
      C*Real.rpow (n:ℝ) (-(3/2:ℝ)) := by
    simpa only [show (-((3:ℕ):ℝ)/2)=-(3/2:ℝ) by norm_num] using hupper n hn x
  apply (div_le_iff₀ hq).mpr
  have h := hp.trans (mul_le_mul_of_nonneg_left hinv hC.le)
  nlinarith only [h]

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
