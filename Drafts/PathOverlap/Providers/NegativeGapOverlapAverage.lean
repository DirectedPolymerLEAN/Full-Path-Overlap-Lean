module

public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFiniteFreeEnergy
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergy
public import Mathlib.Topology.Order.LeftRightNhds

import Drafts.PathOverlap.Frozen.NormalizedFreeEnergyOverlapAverage
import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergySpec
import LeanPractice.PathOverlap.Internal.TemperatureInterval
import Mathlib.Tactic.Linarith

/-! Absorb the error in the deletion estimate at a fixed negative gap. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

theorem Internal.neg_normalized_free_energy_le_overlap_average_of_neg : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (β : AdmissibleTemperature ν)
  (_hβ : β.val ∈ interior (integrableExpSet id ν))
  (_hneg : normalizedFreeEnergy hd ν hmean hsecond hexp β < 0),
  ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (hIndep : iIndepFun ω P)
      (hLaw : ∀ j, IdentDistrib (ω j) id P ν),
    ∀ (N : ℕ+),
      -normalizedFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β ≤
        (C / (N.val : ℝ)) *
          ∑ n : ↥(Finset.Icc (1 : ℕ) N.val),
            ∫ z, expectedIntervalOverlap (N := n.val) hd
              (⟨β.val, β.property.1.le⟩ : ℝ≥0)
              (fun j => ω j z) 1 n.val (Nat.le_refl 1)
              (Finset.mem_Icc.mp n.property).1 (Nat.le_refl n.val) ∂P
) := by
  intro ν _ hm hs ha d hd β hb hn
  obtain ⟨l, r, hlb, hbr, hsub⟩ := Internal.exists_temperature_interval β hb
  have hpos := (hsub (left_mem_Icc.mpr (hlb.trans hbr).le)).1
  have hc : Icc l r ⊆ interior (integrableExpSet id ν) := fun _ ht => (hsub ht).2
  obtain ⟨K, hK, h⟩ := neg_normalized_free_energy_le_expected_overlap_average.{u}
    ν hm hs ha l r hpos (hlb.trans hbr) hc _ (half_pos (neg_pos.mpr hn))
  refine ⟨2 * K, mul_pos two_pos hK, ?_⟩
  intro Ω _ P _ ω hi hl N
  have hN := ((normalizedFreeEnergy_spec hd ν hm hs ha Ω P ω hi hl β).2.2.2.2.1 N).2
  have hdel := h d hd Ω P ω hi hl β.val ⟨hlb.le, hbr.le⟩ N
  rw [mul_div_assoc, mul_assoc]
  linarith! only [hN, hdel]
end
end LeanPractice.PathOverlap
