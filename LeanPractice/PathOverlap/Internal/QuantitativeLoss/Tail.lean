module

public import LeanPractice.PathOverlap.Internal.QuantitativeLoss.Moments
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith

/-! A weighted sum of negative logarithms on enlarged small-sum events.
Each enlarged event is independent of the corresponding logarithm. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical

universe u v

namespace LeanPractice.PathOverlap.Internal.QuantitativeLoss
public section

variable {ι : Type v} {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {π : ι → ℝ} {Y : ι → Ω → ℝ} {Z : Ω → ℝ}

private theorem expected_small_le {X A : Ω → ℝ} {B : ℝ}
    (ha : AEMeasurable A P) (hn : ∀ᵐ z ∂P, 0 ≤ A z) (hx : ∀ᵐ z ∂P, 0 ≤ X z)
    (hz : ∀ᵐ z ∂P, Z z = A z + X z)
    (hf : Integrable (fun z => fluctuation (Z z)) P)
    (ht : Integrable (fun z => truncated (X z)) P)
    (hfl : (∫ z, fluctuation (Z z) ∂P) ≤ 2 * B)
    (htl : (∫ z, truncated (X z) ∂P) ≤ B) :
    (∫ z, small (A z) ∂P) ≤ 76 * B := by
  calc
    _ ≤ ∫ z, 28 * fluctuation (Z z) + 20 * truncated (X z) ∂P := by
      apply integral_mono_ae (integrable_small ha) ((hf.const_mul _).add (ht.const_mul _))
      filter_upwards [hn, hx, hz] with z haz hxz hzz
      exact small_le haz hxz hzz
    _ ≤ _ := by
      rw [integral_add (hf.const_mul _) (ht.const_mul _), integral_const_mul, integral_const_mul]
      linarith only [hfl, htl]

/-- Enlarge the small-sum event separately for each term before summing. -/
theorem tail_bound [Countable ι] {K B : ℝ} (hπ : ∀ i, 0 ≤ π i) (hs : HasSum π 1)
    (hi : iIndepFun Y P) (hp : ∀ᵐ z ∂P, ∀ i, 0 < Y i z)
    (hm : ∀ i, Integrable (Y i) P)
    (hl : ∀ i, Integrable (fun z => negLog (Y i z)) P)
    (hk : ∀ i, (∫ z, negLog (Y i z) ∂P) ≤ K)
    (hsZ : ∀ᵐ z ∂P, HasSum (fun i => π i * Y i z) (Z z))
    (hZ : Integrable Z P) (hpos : ∀ᵐ z ∂P, 0 < Z z)
    (hc : ∀ i, Integrable (fun z => truncated (π i * Y i z)) P)
    (hcl : ∀ i, (∫ z, truncated (π i * Y i z) ∂P) ≤ B)
    (hfl : (∫ z, fluctuation (Z z) ∂P) ≤ 2 * B) :
    let T := fun i z => π i * (negLog (Y i z) * small (Z z - π i * Y i z))
    (∀ᵐ z ∂P, Summable (fun i => T i z)) ∧
      Integrable (fun z => ∑' i, T i z) P ∧
      (∫ z, ∑' i, T i z ∂P) ≤ K * (76 * B) := by
  let A : ι → Ω → ℝ := fun i z => Z z - π i * Y i z
  let T : ι → Ω → ℝ := fun i z => π i * (negLog (Y i z) * small (A i z))
  have ha (i : ι) : AEMeasurable (A i) P :=
    (hZ.sub ((hm i).const_mul (π i))).aemeasurable
  have hend (i : ι) : IndepFun (fun z => negLog (Y i z)) (fun z => small (A i z)) P :=
    (indep_omitted hi hm hsZ i).comp measurable_negLog measurable_small
  have ht (i : ι) : Integrable (T i) P :=
    ((hend i).integrable_mul (hl i) (integrable_small (ha i))).const_mul (π i)
  have hn (i : ι) (z : Ω) : 0 ≤ T i z :=
    mul_nonneg (hπ i) (mul_nonneg (le_max_left _ _) (small_nonneg _))
  have htail (i : ι) : (∫ z, T i z ∂P) ≤ π i * (K * (76 * B)) := by
    have hu : (∫ z, small (A i z) ∂P) ≤ 76 * B :=
      expected_small_le (ha i) (omitted_nonneg hπ hp hsZ i)
        (hp.mono fun _ hy => mul_nonneg (hπ i) (hy i).le)
        (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)
        (integrable_fluctuation hZ hpos) (hc i) hfl (hcl i)
    unfold T
    rw [integral_const_mul,
      (hend i).integral_fun_mul_eq_mul_integral (hl i).aestronglyMeasurable
        (integrable_small (ha i)).aestronglyMeasurable]
    have hk0 : 0 ≤ K := (integral_nonneg (fun z => le_max_left _ _)).trans (hk i)
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hk i) hu
      (integral_nonneg fun _ => small_nonneg _) hk0) (hπ i)
  have hsum := hs.mul_right (K * (76 * B))
  have hnorm : Summable (fun i => ∫ z, ‖T i z‖ ∂P) := by
    simp_rw [Real.norm_of_nonneg (hn _ _)]
    exact Summable.of_nonneg_of_le (fun i => integral_nonneg (hn i)) htail hsum.summable
  obtain ⟨hsumT, hintT⟩ := summable_ae_and_integrable_tsum ht hnorm
  refine ⟨hsumT, hintT, ?_⟩
  rw [one_mul] at hsum
  exact hasSum_le htail (hasSum_integral_of_summable_integral_norm ht hnorm) hsum

/-- Sum the tangent inequality on the small-sum event. On its complement
use only the scalar logarithm inequality. -/
theorem loss_le {y : ι → ℝ} {z : ℝ} (hπ : ∀ i, 0 ≤ π i) (hs : HasSum π 1)
    (hy : ∀ i, 0 < y i) (hz : 0 < z) (hZ : HasSum (fun i => π i * y i) z)
    (ht : Summable (fun i => π i * (negLog (y i) * small (z - π i * y i)))) :
    z - 1 - Real.log z ≤ 3 * fluctuation z +
      ∑' i, π i * (negLog (y i) * small (z - π i * y i)) := by
  by_cases h : 1/2 ≤ z
  · exact le_add_of_le_of_nonneg (loss_le_of_half_le h)
      (tsum_nonneg fun i => mul_nonneg (hπ i) (mul_nonneg (le_max_left _ _) (small_nonneg _)))
  have hsum := (hs.mul_right (1 - Real.log z)).sub (hZ.div_const z)
  rw [one_mul, div_self hz.ne', sub_right_comm, sub_self, zero_sub] at hsum
  apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (fluctuation_nonneg hz.le))
  refine le_trans (by linarith only [not_le.mp h] : z - 1 - Real.log z ≤ -Real.log z) ?_
  refine hasSum_le (fun i => ?_) hsum ht.hasSum
  have hsml : z - π i * y i < 1/2 :=
    lt_of_le_of_lt (sub_le_self _ (mul_nonneg (hπ i) (hy i).le)) (not_le.mp h)
  rw [small, ite_eq_left hsml, mul_one, mul_div_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (tangent (hy i) hz) (hπ i)

end
end LeanPractice.PathOverlap.Internal.QuantitativeLoss
