module

public import LeanPractice.PathOverlap.Internal.FinitePartition
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-! The expected finite free energy depends on the common iid law, not its realization space. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal

public section

theorem canonical_disorder_iIndepFun (d : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    iIndepFun (fun (j : ℕ+ × LatticeSite d) (η : (ℕ+ × LatticeSite d) → ℝ) => η j)
      (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) :=
  iIndepFun_infinitePi (fun _ => measurable_id)

theorem canonical_disorder_identDistrib (d : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (j : ℕ+ × LatticeSite d) :
    IdentDistrib (fun η : (ℕ+ × LatticeSite d) → ℝ => η j) id
      (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) ν := by
  refine ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable, ?_⟩
  rw [Measure.infinitePi_map_eval, Measure.map_id]

theorem identDistrib_iid_common_law {J Ω Ξ : Type*} [Countable J]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : J → Ω → ℝ) (Y : J → Ξ → ℝ)
    (hiX : iIndepFun X P) (hiY : iIndepFun Y Q)
    (hlX : ∀ j, IdentDistrib (X j) id P ν) (hlY : ∀ j, IdentDistrib (Y j) id Q ν) :
    IdentDistrib (fun z j => X j z) (fun z j => Y j z) P Q := by
  have hX (j : J) : P.map (X j) = ν := (hlX j).map_eq.trans Measure.map_id
  have hY (j : J) : Q.map (Y j) = ν := (hlY j).map_eq.trans Measure.map_id
  refine ⟨aemeasurable_pi_iff.2 (fun j => (hlX j).aemeasurable_fst),
    aemeasurable_pi_iff.2 (fun j => (hlY j).aemeasurable_fst), ?_⟩
  rw [hiX.map_fun_eq_infinitePi_map₀' (fun j => (hlX j).aemeasurable_fst),
    hiY.map_fun_eq_infinitePi_map₀' (fun j => (hlY j).aemeasurable_fst)]
  simp only [hX, hY]

theorem originalFiniteFreeEnergy_eq_of_iid_law {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (Y : (ℕ+ × LatticeSite d) → Ξ → ℝ)
    (hiX : iIndepFun X P) (hiY : iIndepFun Y Q)
    (hlX : ∀ j, IdentDistrib (X j) id P ν) (hlY : ∀ j, IdentDistrib (Y j) id Q ν)
    (N : ℕ+) (β : AdmissibleTemperature ν) :
    originalFiniteFreeEnergy hd ν P X hexp hiX hlX N β =
      originalFiniteFreeEnergy hd ν Q Y hexp hiY hlY N β := by
  let b : ℝ≥0 := ⟨β.val, le_of_lt β.property.1⟩
  have hF : Measurable (fun η : (ℕ+ × LatticeSite d) → ℝ =>
      Real.log (partitionFunction hd b η N.val)) :=
    (measurable_partitionFunction hd b (fun j => measurable_pi_apply j) N.val).log
  have h := (identDistrib_iid_common_law ν P Q X Y hiX hiY hlX hlY).comp hF
  exact congrArg (fun r : ℝ => r / (N.val : ℝ)) h.integral_eq

end
end LeanPractice.PathOverlap.Internal
