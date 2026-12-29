module

public import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.EndpointRestartCrossing
public import LeanPractice.PathOverlap.Internal.IIDMeasurableVersions
public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The exact approved endpoint restart statement, below its frozen anchor.

The positive-integer iteration starts at one. Simultaneous measurable versions
are produced from the original iid/law assumptions and then removed by almost
everywhere equality; no measurability, interior-temperature, or doubled-moment
assumption is added to the approved type.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem endpoint_max_tail_restart_core : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (d : ℕ) (hd : 0 < d) (β : ℝ≥0)
  (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
  (v : ℝ) (hv : 1 < v) (L : ℕ+) (p : ℝ≥0∞)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P)
  (_hLaw : ∀ j, IdentDistrib (ω j) id P ν),
  p ≤ P {z | v < normalizedPointToPointPartitionFunctionMax hd ν β hExp
    (fun j => ω j z) L.val} →
  ∀ k : ℕ+,
    p ^ k.val ≤
      P {z | v ^ k.val < normalizedPointToPointPartitionFunctionMax hd ν β hExp
        (fun j => ω j z) (k.val * L.val)}
) := by
  intro ν _ d hd β hExp v hv L p Ω _ P _ ω hIndep hLaw hbase k
  obtain ⟨X, hm, hi, hl, hae⟩ := exists_measurable_iid_versions P ν ω hIndep hLaw
  have hprob (r : ℝ) (n : ℕ) :
      P {z | r < normalizedPointToPointPartitionFunctionMax hd ν β hExp
        (fun j => ω j z) n} =
      P {z | r < normalizedPointToPointPartitionFunctionMax hd ν β hExp
        (fun j => X j z) n} := by
    apply measure_congr
    filter_upwards [hae] with z hz
    rw [hz]
  have hbaseX : p ≤ P {z | v < normalizedPointToPointPartitionFunctionMax hd ν β hExp
      (fun j => X j z) L.val} := hbase.trans_eq (hprob v L.val)
  have hv0 : 0 ≤ v := (zero_lt_one.trans hv).le
  have hpow (n : ℕ) :
      p ^ (n + 1) ≤ P {z | v ^ (n + 1) < normalizedPointToPointPartitionFunctionMax hd ν β hExp
        (fun j => X j z) ((n + 1) * L.val)} := by
    induction n with
    | zero => simpa only [Nat.zero_add, pow_one, one_mul] using hbaseX
    | succ n hn =>
      simpa only [pow_succ, Nat.succ_mul] using
        (mul_le_mul' hn hbaseX).trans
          (measure_endpointMax_restart_step hd ν β hExp P X hm hi hl
            (v ^ (n + 1)) v (pow_nonneg hv0 _) hv0 ((n + 1) * L.val) L.val)
  rw [hprob]
  simpa only [PNat.natPred_add_one] using hpow k.natPred

end
end LeanPractice.PathOverlap.Internal
