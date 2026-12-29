module

public import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.EndpointTailLaw
public import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.EndpointRestartMeasurable
import Mathlib.MeasureTheory.Measure.Continuity

/-!
Finite-window endpoint events depend only on the common iid law. A strict
lower bound for the infinite endpoint event yields a positive finite window.
These ordinary implementation lemmas use the existing literal partition
functions and maxima, without introducing a new random field or a definition.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace LeanPractice.PathOverlap.Internal
public section

theorem measure_finite_endpoint_exceedance_eq_of_iid_law
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (Y : (ℕ+ × LatticeSite d) → Ξ → ℝ)
    (hiX : iIndepFun X P) (hiY : iIndepFun Y Q)
    (hlX : ∀ j, IdentDistrib (X j) id P ν) (hlY : ∀ j, IdentDistrib (Y j) id Q ν)
    (N : ℕ) (v : ℝ) :
    P {z | v < normalizedPointToPointPartitionFunctionMax hd ν β hExp
        (fun j => X j z) N} =
      Q {z | v < normalizedPointToPointPartitionFunctionMax hd ν β hExp
        (fun j => Y j z) N} := by
  exact (identDistrib_iid_common_law ν P Q X Y hiX hiY hlX hlY).measure_mem_eq
    (measurableSet_lt_normalizedPointToPointPartitionFunctionMax hd ν β hExp N v)

theorem exists_positive_endpoint_window_of_strict_tail
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (Q : Measure ((ℕ+ × LatticeSite d) → ℝ)) (v : ℝ) (p : ℝ≥0∞)
    (hp : p < Q {η | ∃ (n : ℕ) (x : LatticeSite d),
      v < normalizedPointToPointPartitionFunction hd ν β hExp η n x}) :
    ∃ L : ℕ+, p ≤ Q {η |
      v < normalizedPointToPointPartitionFunctionMax hd ν β hExp η L.val} := by
  let A : ℕ → Set ((ℕ+ × LatticeSite d) → ℝ) := fun N =>
    {η | v < normalizedPointToPointPartitionFunctionMax hd ν β hExp η N}
  have hmono : Monotone A := by
    intro M N hMN η hη
    obtain ⟨n, hn, x, hx⟩ :=
      (lt_normalizedPointToPointPartitionFunctionMax_iff hd ν β hExp η M v).1 hη
    exact (lt_normalizedPointToPointPartitionFunctionMax_iff hd ν β hExp η N v).2
      ⟨n, hn.trans hMN, x, hx⟩
  have hUnion : {η | ∃ (n : ℕ) (x : LatticeSite d),
      v < normalizedPointToPointPartitionFunction hd ν β hExp η n x} = ⋃ N, A N := by
    ext η
    constructor
    · rintro ⟨n, x, hx⟩
      exact mem_iUnion.2 ⟨n,
        (lt_normalizedPointToPointPartitionFunctionMax_iff hd ν β hExp η n v).2
          ⟨n, le_rfl, x, hx⟩⟩
    · intro hη
      obtain ⟨N, hN⟩ := mem_iUnion.1 hη
      obtain ⟨n, _, x, hx⟩ :=
        (lt_normalizedPointToPointPartitionFunctionMax_iff hd ν β hExp η N v).1 hN
      exact ⟨n, x, hx⟩
  have hpSup : p < ⨆ N, Q (A N) := by
    rw [← hmono.measure_iUnion, ← hUnion]
    exact hp
  obtain ⟨N, hN⟩ := lt_iSup_iff.1 hpSup
  exact ⟨⟨N + 1, Nat.succ_pos N⟩,
    hN.le.trans (measure_mono (hmono (Nat.le_succ N)))⟩

end
end LeanPractice.PathOverlap.Internal
