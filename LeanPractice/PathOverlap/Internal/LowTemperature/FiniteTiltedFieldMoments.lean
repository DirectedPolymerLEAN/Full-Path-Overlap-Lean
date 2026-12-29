module

public import LeanPractice.PathOverlap.Internal.LowTemperature.NearZeroTiltedLp
public import LeanPractice.PathOverlap.Internal.LowTemperature.FiniteProductTiltIndependence
import Mathlib.Tactic.NormNum

/-! Actual centered coordinate moments under the approved deterministic finite selection tilt. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
universe u v
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem exists_near_zero_finiteTilt_centered_field_moments
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν) = 0)
    (hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t < r →
      ∃ hExp : Integrable (fun x : ℝ => Real.exp (t * x)) ν,
      ∀ (ι : Type u) (Ω : Type v) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
        (_hi : iIndepFun X P) (_hLaw : ∀ j, IdentDistrib (X j) id P ν) (A : Finset ι),
      let Q := P.withDensity (fun z => ENNReal.ofReal
        (finiteEnvironmentTiltDensity ν t hExp A (fun j => X j z)))
      let m (j : ι) := if j ∈ A then (∫ x : ℝ, x ∂(ν.tilted (fun x : ℝ => t * x))) else 0
      IsProbabilityMeasure Q ∧ iIndepFun (fun j z => X j z - m j) Q ∧
      (∀ j, (∫ z, X j z ∂Q) = m j) ∧
      ∀ j, MemLp (fun z => X j z - m j) 2 Q ∧
        (∫ z, X j z - m j ∂Q) = 0 ∧
        (∫ z, (X j z - m j) ^ 2 ∂Q) ≤ 2 ∧
        (j ∈ A → t / 2 ≤ m j) := by
  obtain ⟨r, hr, hlocal⟩ := exists_near_zero_tilted_L2_moments ν hmean hsecond hexp
  refine ⟨r, hr, fun t ht htr => ?_⟩
  obtain ⟨hExp, hLnu, hLt, hMt, hVt⟩ := hlocal t ht htr
  refine ⟨hExp, ?_⟩
  intro ι Ω _ P _ X hi hLaw A
  let Q := P.withDensity (fun z => ENNReal.ofReal
    (finiteEnvironmentTiltDensity ν t hExp A (fun j => X j z)))
  let m (j : ι) := if j ∈ A then (∫ x : ℝ, x ∂(ν.tilted (fun x : ℝ => t * x))) else 0
  have h : IsProbabilityMeasure Q ∧ iIndepFun X Q ∧
      ∀ j, IdentDistrib (X j) id Q (if j ∈ A then ν.tilted (fun x : ℝ => t * x) else ν) :=
    isProbabilityMeasure_iIndepFun_identDistrib_withDensity_finiteEnvironmentTiltDensity
      ν t hExp P X hi hLaw A
  let : IsProbabilityMeasure Q := h.1
  have hLX (j : ι) : MemLp (X j) 2 Q := by
    have hj := h.2.2 j
    by_cases hja : j ∈ A
    · rw [ite_eq_left hja] at hj
      exact hj.memLp_iff.mpr hLt
    · rw [ite_eq_right hja] at hj
      exact hj.memLp_iff.mpr hLnu
  have hM (j : ι) : (∫ z, X j z ∂Q) = m j := by
    have hj := h.2.2 j
    by_cases hja : j ∈ A
    · rw [ite_eq_left hja] at hj
      simpa only [m, ite_eq_left hja, id_eq] using hj.integral_eq
    · rw [ite_eq_right hja] at hj
      simpa only [m, ite_eq_right hja, id_eq, hmean] using hj.integral_eq
  refine ⟨h.1, h.2.1.comp (fun j x => x - m j) (fun j => measurable_id.sub_const (m j)), hM, ?_⟩
  intro j
  have hLc : MemLp (fun z => X j z - m j) 2 Q := (hLX j).sub (memLp_const (m j))
  refine ⟨hLc, ?_, ?_, ?_⟩
  · rw [integral_sub ((hLX j).integrable one_le_two) (integrable_const (m j)), hM]
    simp only [integral_const, probReal_univ, one_smul, sub_self]
  · have hj := h.2.2 j
    by_cases hja : j ∈ A
    · rw [ite_eq_left hja] at hj
      have he := (hj.sub_const (m j)).sq.integral_eq
      change (∫ z, (X j z - m j) ^ 2 ∂Q) =
        (∫ x : ℝ, (x - m j) ^ 2 ∂(ν.tilted (fun x : ℝ => t * x))) at he
      rw [he]
      simpa only [m, ite_eq_left hja] using hVt
    · rw [ite_eq_right hja] at hj
      have he := (hj.sub_const (m j)).sq.integral_eq
      change (∫ z, (X j z - m j) ^ 2 ∂Q) = (∫ x : ℝ, (x - m j) ^ 2 ∂ν) at he
      rw [he]
      simp only [m, ite_eq_right hja, sub_zero, hsecond]
      norm_num
  · intro hja
    simpa only [m, ite_eq_left hja] using hMt

end
end LeanPractice.PathOverlap.Internal.LowTemperature
