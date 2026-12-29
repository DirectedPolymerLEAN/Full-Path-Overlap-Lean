module

public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
public import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.ShortBlockLaw
public import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.ShortBlockUnion
public import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.ShortBlockScales
import Drafts.PathOverlap.Frozen.StrongDisorderEndpointTail
import Drafts.PathOverlap.Frozen.EndpointMaximumRestart
import Mathlib.Tactic

/-!
The approved short-block tail conclusion, with its constants chosen before the
realization probability space. The canonical iid field is used only to choose
a common finite window. Strong disorder is used on the actual realization;
its global endpoint tail is transferred across probability spaces when needed.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem short_block_tail_of_strong_disorder_core : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (hd3 : 3 ≤ d) (β : AdmissibleTemperature ν),
  let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  ∀ (ρ : ℝ), 0 < ρ →
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 1 < U₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P)
      (_hLaw : ∀ j, IdentDistrib (ω j) id P ν),
      StrongDisorder hd ν β₀ β.property.2 P ω →
      ∀ u : ℝ, U₀ ≤ u →
        ∃ s : ℕ+, (s.val : ℝ) ≤ C * Real.log u ∧
          ENNReal.ofReal (Real.rpow u (-1 - ρ)) ≤
            P {z | u < normalizedPartitionFunction hd ν β₀ β.property.2
              (fun j => ω j z) s.val}
) :=
by
  intro ν hν hmean hsecond hexp d hd hd3 β
  dsimp only
  intro ρ hρ
  let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  have hρ4 : 0 < ρ / 4 := div_pos hρ (by norm_num)
  obtain ⟨v, hv, _, htail⟩ :=
    LeanPractice.PathOverlap.arbitrarily_large_endpoint_tail_of_strong_disorder.{u}
      ν hmean hsecond hexp d hd hd3 β (ρ / 4) hρ4 2
  have hv0 : 0 < v := zero_lt_one.trans hv
  let Q : Measure ((ℕ+ × LatticeSite d) → ℝ) :=
    Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let Y : (ℕ+ × LatticeSite d) → ((ℕ+ × LatticeSite d) → ℝ) → ℝ :=
    fun j η => η j
  have hiY : iIndepFun Y Q := canonical_disorder_iIndepFun d ν
  have hlY : ∀ j, IdentDistrib (Y j) id Q ν := canonical_disorder_identDistrib d ν
  let p : ℝ≥0∞ := ENNReal.ofReal (Real.rpow v (-1 - ρ / 2))
  have hstrict : p < ENNReal.ofReal (Real.rpow v (-1 - ρ / 4)) := by
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.rpow_nonneg hv0.le _)).2
    exact Real.rpow_lt_rpow_of_exponent_lt hv (by linarith only [hρ])
  by_cases hcanonical : p < Q {η | ∃ (n : ℕ) (x : LatticeSite d),
      v < normalizedPointToPointPartitionFunction hd ν β₀ β.property.2 η n x}
  · obtain ⟨L, hL⟩ := exists_positive_endpoint_window_of_strict_tail
      hd ν β₀ β.property.2 Q v p hcanonical
    obtain ⟨C, hC, U₀, hvU₀, hU₀, hscales⟩ := exists_short_block_scales ρ v L hρ hv
    refine ⟨C, hC, U₀, hU₀, ?_⟩
    intro Ω mΩ P hP ω hi hl _hSD u hu
    have hu1 : 1 < u := hU₀.trans_le hu
    have hbase : p ≤ P {z | v < normalizedPointToPointPartitionFunctionMax
        hd ν β₀ β.property.2 (fun j => ω j z) L.val} := by
      rw [measure_finite_endpoint_exceedance_eq_of_iid_law hd ν β₀ β.property.2
        P Q ω Y hi hiY hl hlY L.val v]
      exact hL
    obtain ⟨k, hku, hklog, hktail⟩ := hscales u hu
    have hk := LeanPractice.PathOverlap.endpoint_max_tail_restart ν d hd β₀ β.property.2
      v hv L p Ω P ω hi hl hbase k
    have hpPow : p ^ k.val =
        ENNReal.ofReal (Real.rpow v (-(k.val : ℝ) * (1 + ρ / 2))) := by
      have hpow : (Real.rpow v (-1 - ρ / 2)) ^ k.val =
          Real.rpow v (-(k.val : ℝ) * (1 + ρ / 2)) := by
        simp only [Real.rpow_eq_pow]
        rw [← Real.rpow_mul_natCast hv0.le]
        congr 1
        ring
      calc
        p ^ k.val = ENNReal.ofReal ((Real.rpow v (-1 - ρ / 2)) ^ k.val) := by
          exact (ENNReal.ofReal_pow (by
            simpa only [Real.rpow_eq_pow] using
              Real.rpow_nonneg hv0.le (-1 - ρ / 2)) k.val).symm
        _ = _ := congrArg ENNReal.ofReal hpow
    rw [hpPow] at hk
    let N : ℕ+ := ⟨k.val * L.val, Nat.mul_pos k.property L.property⟩
    have hlarge : ENNReal.ofReal (Real.rpow v (-(k.val : ℝ) * (1 + ρ / 2))) ≤
        P {z | u < normalizedPointToPointPartitionFunctionMax hd ν β₀ β.property.2
          (fun j => ω j z) N.val} := by
      have hsub : {z | v ^ k.val < normalizedPointToPointPartitionFunctionMax
          hd ν β₀ β.property.2 (fun j => ω j z) (k.val * L.val)} ⊆
          {z | u < normalizedPointToPointPartitionFunctionMax
            hd ν β₀ β.property.2 (fun j => ω j z) (k.val * L.val)} :=
        fun _ hz => hku.trans hz
      have h := hk.trans (measure_mono hsub)
      simpa only [N, PNat.mk_coe] using h
    obtain ⟨s, hs, hstime⟩ := exists_positive_time_tail_of_endpoint_max_tail
      hd ν β₀ β.property.2 P ω N u
      (Real.rpow v (-(k.val : ℝ) * (1 + ρ / 2))) hu1 hlarge
    have hsNat : s.val ≤ k.val * L.val := by
      simpa only [N, PNat.mk_coe] using hs
    have hsReal : (s.val : ℝ) ≤ ((k.val * L.val : ℕ) : ℝ) := by exact_mod_cast hsNat
    refine ⟨s, hsReal.trans hklog, ?_⟩
    apply (ENNReal.ofReal_le_ofReal hktail).trans
    simpa only [N, PNat.mk_coe, Nat.cast_mul] using hstime
  · refine ⟨1, zero_lt_one, 2, by norm_num, ?_⟩
    intro Ω mΩ P hP ω hi hl hSD
    have hactual := htail Ω P ω hi hl hSD
    have heq := measure_endpoint_exceedance_eq_of_iid_law hd ν β₀ β.property.2
      P Q ω Y hi hiY hl hlY v hv0.le
    rw [heq] at hactual
    exact (hcanonical (hstrict.trans_le hactual)).elim

end
end LeanPractice.PathOverlap.Internal
