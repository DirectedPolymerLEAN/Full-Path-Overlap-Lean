module

public import LeanPractice.PathOverlap.PartitionMaxima
public import LeanPractice.PathOverlap.Internal.IidFreeEnergy
import LeanPractice.PathOverlap.Internal.EndpointPartitionKernel

/-!
The supremum in (A.5) is measurable and its law depends only on the common
law of the independent disorder variables. It may take the value infinity.
The proof uses the law of the entire field from `Internal.IidFreeEnergy`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace LeanPractice.PathOverlap.Internal
public section

theorem measurable_normalized_endpoint_supremum
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν) :
    Measurable (fun η : (ℕ+ × LatticeSite d) → ℝ =>
      ⨆ n : ℕ, ⨆ x : LatticeSite d,
        ENNReal.ofReal (normalizedPointToPointPartitionFunction hd ν β hExp η n x)) := by
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro x
  have hm := measurable_endpointPartitionKernel_coeff_throughTime hd ν β hExp
    (fun (j : ℕ+ × LatticeSite d) (η : (ℕ+ × LatticeSite d) → ℝ) => η j)
    n (fun j _ => measurable_pi_apply j) x
  have hp : Measurable (fun η : (ℕ+ × LatticeSite d) → ℝ =>
      normalizedPointToPointPartitionFunction hd ν β hExp η n x) := by
    simpa only [endpointPartitionKernel_coeff] using hm
  exact hp.ennreal_ofReal

theorem identDistrib_normalized_endpoint_supremum
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (Y : (ℕ+ × LatticeSite d) → Ξ → ℝ)
    (hiX : iIndepFun X P) (hiY : iIndepFun Y Q)
    (hlX : ∀ j, IdentDistrib (X j) id P ν) (hlY : ∀ j, IdentDistrib (Y j) id Q ν) :
    IdentDistrib
      (fun z => ⨆ n : ℕ, ⨆ x : LatticeSite d,
        ENNReal.ofReal (normalizedPointToPointPartitionFunction hd ν β hExp
          (fun j => X j z) n x))
      (fun z => ⨆ n : ℕ, ⨆ x : LatticeSite d,
        ENNReal.ofReal (normalizedPointToPointPartitionFunction hd ν β hExp
          (fun j => Y j z) n x)) P Q := by
  exact (identDistrib_iid_common_law ν P Q X Y hiX hiY hlX hlY).comp
    (measurable_normalized_endpoint_supremum hd ν β hExp)

theorem measure_endpoint_exceedance_eq_of_iid_law
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (Y : (ℕ+ × LatticeSite d) → Ξ → ℝ)
    (hiX : iIndepFun X P) (hiY : iIndepFun Y Q)
    (hlX : ∀ j, IdentDistrib (X j) id P ν) (hlY : ∀ j, IdentDistrib (Y j) id Q ν)
    (u : ℝ) (hu : 0 ≤ u) :
    P {z | ∃ (n : ℕ) (x : LatticeSite d),
        u < normalizedPointToPointPartitionFunction hd ν β hExp (fun j => X j z) n x} =
      Q {z | ∃ (n : ℕ) (x : LatticeSite d),
        u < normalizedPointToPointPartitionFunction hd ν β hExp (fun j => Y j z) n x} := by
  have h := identDistrib_normalized_endpoint_supremum hd ν β hExp
    P Q X Y hiX hiY hlX hlY
  have hmeasure := h.measure_mem_eq (s := Ioi (ENNReal.ofReal u)) measurableSet_Ioi
  simpa only [preimage, mem_Ioi, lt_iSup_iff,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu] using hmeasure

end
end LeanPractice.PathOverlap.Internal
