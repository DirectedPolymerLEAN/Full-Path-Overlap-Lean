module

public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergySpec
import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith

/-! The elementary implication from negative normalized free energy to strong disorder.
For both directions see `strong_disorder_iff_normalized_free_energy_neg`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

/-- A strictly negative logarithmic rate forces a positive sequence to tend to zero.
The logarithmic rate uses positive natural indices; the conclusion includes all
natural indices, so the initial zero index causes no change to the limit. -/
theorem tendsto_zero_of_tendsto_log_div_nat_neg (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (F : ℝ) (hF : F < 0)
    (hlog : Tendsto (fun n : ℕ+ => Real.log (a n.val) / (n.val : ℝ))
      atTop (𝓝 F)) : Tendsto a atTop (𝓝 (0 : ℝ)) := by
  have hhalf : F < F / 2 := by linarith only [hF]
  have hupper : ∀ᶠ n : ℕ+ in atTop,
      Real.log (a n.val) ≤ (n.val : ℝ) * (F / 2) := by
    filter_upwards [(tendsto_order.mp hlog).2 (F / 2) hhalf] with n hn
    have hnpos : 0 < (n.val : ℝ) := Nat.cast_pos.mpr n.property
    have h := (div_lt_iff₀ hnpos).mp hn
    exact h.le.trans_eq (mul_comm _ _)
  have hn : Tendsto (fun n : ℕ+ => (n.val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hlinear : Tendsto (fun n : ℕ+ => (n.val : ℝ) * (F / 2)) atTop atBot :=
    hn.atTop_mul_const_of_neg (by linarith only [hF])
  have hlogBot : Tendsto (fun n : ℕ+ => Real.log (a n.val)) atTop atBot :=
    tendsto_atBot_mono' atTop hupper hlinear
  apply PNat.tendsto_comp_val_iff.mp
  exact (Real.tendsto_exp_atBot.comp hlogBot).congr'
    (Eventually.of_forall fun n => Real.exp_log (ha n.val))

theorem normalizedPartitionFunction_pos {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    0 < normalizedPartitionFunction hd ν β hExp ω N := by
  exact mul_pos (Real.exp_pos _) (partitionFunction_pos hd β ω N)

/-- The reverse direction of prop:supercritical-gap, from the actual certified
almost-sure normalized-free-energy limit and the literal strong-disorder predicate. -/
theorem strong_disorder_of_normalized_free_energy_neg
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (d : ℕ) (hd : 0 < d) (β : AdmissibleTemperature ν)
    (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (hF : normalizedFreeEnergy hd ν hmean hsecond hexp β < 0) :
    let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
    StrongDisorder hd ν β₀ β.property.2 P ω := by
  let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  have hlim := (normalizedFreeEnergy_spec hd ν hmean hsecond hexp
    Ω P ω hIndep hLaw β).2.1
  change ∀ᵐ z ∂P, Tendsto
    (fun N : ℕ => normalizedPartitionFunction hd ν β₀ β.property.2 (fun j => ω j z) N)
    atTop (𝓝 (0 : ℝ))
  refine hlim.mono ?_
  intro z hz
  exact tendsto_zero_of_tendsto_log_div_nat_neg
    (fun N => normalizedPartitionFunction hd ν β₀ β.property.2 (fun j => ω j z) N)
    (fun N => normalizedPartitionFunction_pos hd ν β₀ β.property.2 (fun j => ω j z) N)
    (normalizedFreeEnergy hd ν hmean hsecond hexp β) hF hz

end
end LeanPractice.PathOverlap.Internal
