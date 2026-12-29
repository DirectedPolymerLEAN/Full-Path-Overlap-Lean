module

public import LeanPractice.PathOverlap.WeightedSumLogDefect

/-! Reindex the frozen finite-vector theorem on an arbitrary finite type. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology

universe u v

namespace LeanPractice.PathOverlap.Internal

public section

theorem finite_weighted_sum_log_defect
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
    (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (β : ℝ), β ∈ Icc βmin βmax →
      ∀ (ι : Type v) [Fintype ι] (π : ι → ℝ), (∀ i, 0 ≤ π i) → (∑ i, π i) = 1 →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : ι → Ω → ℝ), iIndepFun Y P →
        (∀ i, IdentDistrib (Y i) (fun x => Real.exp (β * x - cgf id ν β)) P ν) →
        let Z : Ω → ℝ := fun z => ∑ i, π i * Y i z
        let q : ι → Ω → ℝ := fun i z => π i * Y i z / Z z
        0 ≤ -(∫ z, Real.log (Z z) ∂P) ∧
        -(∫ z, Real.log (Z z) ∂P) ≤ ε + C * (∫ z, (∑ i, (q i z) ^ 2) ∂P) := by
  obtain ⟨C, hC, h⟩ := LeanPractice.PathOverlap.weighted_sum_log_defect.{u}
    ν hmean hsecond hexp βmin βmax hmin hmax hI ε hε
  refine ⟨C, hC, ?_⟩
  intro β hβ ι inst π hπ hsum Ω mΩ P hP Y hIndep hLaw
  let e := (Fintype.equivFin ι).symm
  have hsum' : (∑ j : Fin (Fintype.card ι), π (e j)) = 1 := (e.sum_comp π).trans hsum
  have hZ (z : Ω) :
      (∑ j : Fin (Fintype.card ι), π (e j) * Y (e j) z) = ∑ i, π i * Y i z :=
    e.sum_comp (fun i => π i * Y i z)
  have hr := h β hβ (Fintype.card ι) (fun j => π (e j)) (fun j => hπ (e j)) hsum'
    Ω P (fun j => Y (e j)) (hIndep.precomp e.injective) (fun j => hLaw (e j))
  dsimp only at hr ⊢
  simp_rw [hZ] at hr
  refine ⟨hr.1, ?_⟩
  convert hr.2 using 3
  apply integral_congr_ae
  exact Eventually.of_forall fun z =>
    (e.sum_comp (fun i => (π i * Y i z / (∑ j, π j * Y j z)) ^ 2)).symm

end
end LeanPractice.PathOverlap.Internal
