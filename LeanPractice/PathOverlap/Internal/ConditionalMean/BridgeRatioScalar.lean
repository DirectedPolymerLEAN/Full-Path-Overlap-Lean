module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Scalar division estimate used after the actual renewal bounds are produced. -/

namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- A proper renewal lower bound and a defective renewal upper bound control
their ratio uniformly in the macroscopic time window. All local premises are
discharged by actual-law producers in the subsequent application. -/
theorem ratio_bound_of_renewal_bounds (u v δ κ c ε θ X t : ℝ)
    (hX : 0 < X) (hκ : 0 < κ) (hc : 0 < c) (hε : 0 < ε) (hθ : 0 < θ)
    (hu : κ / Real.sqrt X ≤ u) (hδ : c * θ / Real.sqrt X ≤ δ)
    (ht : ε * X ≤ t) (hv : v ≤ 1 / ((t + 1) * δ)) :
    v / u ≤ (1 / (κ * c)) / (ε * θ) := by
  have hsqrt : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hupos : 0 < u := (div_pos hκ hsqrt).trans_le hu
  have hδpos : 0 < δ := (div_pos (mul_pos hc hθ) hsqrt).trans_le hδ
  have htpos : 0 < t := (mul_pos hε hX).trans_le ht
  have ht1 : ε * X ≤ t + 1 := by linarith only [ht]
  have heq : (ε * X) * (c * θ / Real.sqrt X) * (κ / Real.sqrt X) =
      (κ * c) * (ε * θ) := by
    calc
      _ = ((κ * c) * (ε * θ)) * (X / (Real.sqrt X) ^ 2) := by
        field_simp [hsqrt.ne']
      _ = _ := by rw [Real.sq_sqrt hX.le, div_self hX.ne', mul_one]
  have hden : (κ * c) * (ε * θ) ≤ ((t + 1) * δ) * u := by
    calc
      _ = (ε * X) * (c * θ / Real.sqrt X) * (κ / Real.sqrt X) := heq.symm
      _ ≤ ((t + 1) * δ) * (κ / Real.sqrt X) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul ht1 hδ (by positivity) (by positivity)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  calc
    v / u ≤ (1 / ((t + 1) * δ)) / u := div_le_div_of_nonneg_right hv hupos.le
    _ = 1 / (((t + 1) * δ) * u) := by rw [div_div]
    _ ≤ 1 / ((κ * c) * (ε * θ)) :=
      one_div_le_one_div_of_le (mul_pos (mul_pos hκ hc) (mul_pos hε hθ)) hden
    _ = _ := by rw [div_div]

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
