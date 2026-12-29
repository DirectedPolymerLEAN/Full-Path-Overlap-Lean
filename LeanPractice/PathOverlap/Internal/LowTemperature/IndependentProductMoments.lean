module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-! Ordinary finite-product moment identities. No project mathematical inputs. -/

open MeasureTheory ProbabilityTheory
open scoped Classical
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ}

theorem independent_pair_memLp_two (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) {i j : ι} (hij : i ≠ j) :
    MemLp (fun z => X i z * X j z) 2 μ := by
  have hs := (hInd.indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hi := hs.integrable_mul (hLp i).integrable_sq (hLp j).integrable_sq
  apply (memLp_two_iff_integrable_sq
    ((hLp i).aestronglyMeasurable.mul (hLp j).aestronglyMeasurable)).mpr
  refine hi.congr (Filter.Eventually.of_forall ?_)
  intro z
  simp only [Function.comp_def, Pi.mul_apply, id_eq, mul_pow]

theorem independent_pair_integral_zero (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) (hMean : ∀ i, ∫ z, X i z ∂μ = 0)
    {i j : ι} (hij : i ≠ j) :
    (∫ z, X i z * X j z ∂μ) = 0 := by
  rw [(hInd.indepFun hij).integral_fun_mul_eq_mul_integral
    (hLp i).aestronglyMeasurable (hLp j).aestronglyMeasurable, hMean, zero_mul]

theorem independent_pair_square_integral (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) {i j : ι} (hij : i ≠ j) :
    (∫ z, (X i z * X j z) ^ 2 ∂μ) =
      (∫ z, (X i z) ^ 2 ∂μ) * (∫ z, (X j z) ^ 2 ∂μ) := by
  have hs := (hInd.indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  simpa only [Function.comp_def, id_eq, mul_pow] using hs.integral_fun_mul_eq_mul_integral
    ((hLp i).aestronglyMeasurable.pow 2) ((hLp j).aestronglyMeasurable.pow 2)

theorem independent_pair_mul_square_integral_zero (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) (hMean : ∀ i, ∫ z, X i z ∂μ = 0)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∫ z, (X j z * X k z) * (X i z) ^ 2 ∂μ) = 0 := by
  have h := hInd.indepFun_mul_left₀
    (fun a => (hLp a).aestronglyMeasurable.aemeasurable) j k i hij.symm hik.symm
  have hs : IndepFun (fun z => X j z * X k z) (fun z => (X i z) ^ 2) μ := by
    simpa only [Function.comp_def, id_eq, Pi.mul_apply] using
      h.comp measurable_id (measurable_id.pow_const 2)
  rw [hs.integral_fun_mul_eq_mul_integral
    ((hLp j).aestronglyMeasurable.mul (hLp k).aestronglyMeasurable)
    ((hLp i).aestronglyMeasurable.pow 2)]
  rw [independent_pair_integral_zero hInd hLp hMean hjk, zero_mul]


/-- Only the two pair matchings survive for distinct indices within each pair. -/
theorem independent_fourth_pair_integral (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) (hMean : ∀ i, ∫ z, X i z ∂μ = 0)
    (i j k l : ι) (hij : i ≠ j) (hkl : k ≠ l) :
    (∫ z, (X i z * X j z) * (X k z * X l z) ∂μ) =
      (if k = i ∧ l = j then
        (∫ z, (X i z) ^ 2 ∂μ) * (∫ z, (X j z) ^ 2 ∂μ) else 0) +
      (if k = j ∧ l = i then
        (∫ z, (X i z) ^ 2 ∂μ) * (∫ z, (X j z) ^ 2 ∂μ) else 0) := by
  classical
  by_cases hki : k = i
  · subst k
    by_cases hlj : l = j
    · subst l
      calc
        _ = ∫ z, (X i z * X j z) ^ 2 ∂μ := by congr 1; funext z; ring
        _ = _ := independent_pair_square_integral hInd hLp hij
        _ = _ := by simp [hij, hij.symm]
    · calc
        _ = ∫ z, (X j z * X l z) * (X i z) ^ 2 ∂μ := by
          congr 1; funext z; ring
        _ = 0 := independent_pair_mul_square_integral_zero hInd hLp hMean hij hkl (Ne.symm hlj)
        _ = _ := by simp [hlj, hij]
  by_cases hli : l = i
  · subst l
    by_cases hkj : k = j
    · subst k
      calc
        _ = ∫ z, (X i z * X j z) ^ 2 ∂μ := by congr 1; funext z; ring
        _ = _ := independent_pair_square_integral hInd hLp hij
        _ = _ := by simp [hij, hij.symm]
    · calc
        _ = ∫ z, (X j z * X k z) * (X i z) ^ 2 ∂μ := by
          congr 1; funext z; ring
        _ = 0 := independent_pair_mul_square_integral_zero hInd hLp hMean hij (Ne.symm hki) (Ne.symm hkj)
        _ = _ := by simp [hki, hkj]
  by_cases hkj : k = j
  · subst k
    calc
      _ = ∫ z, (X i z * X l z) * (X j z) ^ 2 ∂μ := by
        congr 1; funext z; ring
      _ = 0 := independent_pair_mul_square_integral_zero hInd hLp hMean hij.symm hkl (Ne.symm hli)
      _ = _ := by simp [hij.symm, hli]
  by_cases hlj : l = j
  · subst l
    calc
      _ = ∫ z, (X i z * X k z) * (X j z) ^ 2 ∂μ := by
        congr 1; funext z; ring
      _ = 0 := independent_pair_mul_square_integral_zero hInd hLp hMean hij.symm (Ne.symm hkj) (Ne.symm hki)
      _ = _ := by simp [hki, hij.symm]
  have h := hInd.indepFun_mul_mul₀
    (fun a => (hLp a).aestronglyMeasurable.aemeasurable) i j k l
    (Ne.symm hki) (Ne.symm hli) (Ne.symm hkj) (Ne.symm hlj)
  have he := h.integral_fun_mul_eq_mul_integral
    ((hLp i).aestronglyMeasurable.mul (hLp j).aestronglyMeasurable)
    ((hLp k).aestronglyMeasurable.mul (hLp l).aestronglyMeasurable)
  simp only [Pi.mul_apply] at he
  rw [he, independent_pair_integral_zero hInd hLp hMean hij, zero_mul]
  simp [hki, hkj]

end
end LeanPractice.PathOverlap.Internal.LowTemperature
