module

public import LeanPractice.PathOverlap.Frozen.Revised.AnnealedFreeEnergy
public import LeanPractice.PathOverlap.Frozen.Revised.ExpectedIntervalOverlap
public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Order.LiminfLimsup

import Drafts.PathOverlap.Frozen.InfiniteAnnealedIntervalOverlap
import Drafts.PathOverlap.Frozen.StrongDisorderFreeEnergyGap
import Drafts.PathOverlap.Frozen.FiniteNegativeFreeEnergyIntervalOverlap
import Drafts.PathOverlap.Frozen.VanishingOverlapFinite

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

theorem Internal.full_path_overlap : (
∀ (d : ℕ) (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (β : ℝ≥0) (hβ : 0 < β),
  ((annealedFreeEnergy ν β = ⊤ ∨
      (∫ x : ℝ, x ∂ν) = 0 ∧ (∫ x : ℝ, x ^ 2 ∂ν) = 1 ∧
      (∃ t : ℝ, 0 < t ∧ Integrable (fun x : ℝ => Real.exp (t * |x|)) ν) ∧
      ∃ hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν,
        StrongDisorder hd ν β hExp P ω) →
    ∀ η : ℝ, η ∈ Ioc (0 : ℝ) 1 →
      let q (N : ℕ+) (δ : ℝ) : ℝ :=
        P.real {z | ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
          η * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧
          expectedIntervalOverlap (N := N.val) hd β (fun k => ω k z)
            i j hi hij hj ≤ δ}
      Tendsto (fun δ : ℝ => limsup (fun N : ℕ+ => q N δ) atTop)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) ∧
  (∀ (hmean : (∫ x : ℝ, x ∂ν) = 0) (hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun x : ℝ => Real.exp (t * |x|)) ν)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν),
    normalizedFreeEnergy hd ν hmean hsecond hexp ⟨(β : ℝ), hβ, hExp⟩ = 0 →
      let R : ℕ+ → Ω → ℝ := fun N z =>
        expectedIntervalOverlap (N := N.val) hd β (fun k => ω k z)
          1 N.val (Nat.le_refl 1) (Nat.succ_le_of_lt N.property) (Nat.le_refl N.val)
      (∀ N : ℕ+, Integrable (R N) P) ∧
      Tendsto (fun N : ℕ+ => ∫ z, R N z ∂P) atTop (𝓝 (0 : ℝ)))
) := by
  intro d hd ν _ Ω _ P _ ω hi hl β hb
  constructor
  · intro h η hη
    rcases h with hInf | ⟨hm, hs, he, hE, hStrong⟩
    · have h := infinite_annealed_interval_overlap_probability_tendsto_zero
        d hd ν Ω P ω hi hl β hb hInf η hη
      dsimp only at h ⊢
      refine Tendsto.congr' (Eventually.of_forall fun δ => ?_) h
      apply congrArg (fun f : ℕ+ → ℝ => limsup f atTop)
      funext N
      apply congrArg P.real
      ext z
      constructor
      · rintro ⟨a,b,ha,hab,hb,hlen,hr⟩
        refine ⟨a,b,ha,hab,hb,?_,hr⟩
        rwa [Nat.card_Icc, show b + 1 - a = b - a + 1 by omega]
      · rintro ⟨a,b,ha,hab,hb,hlen,hr⟩
        refine ⟨a,b,ha,hab,hb,?_,hr⟩
        rwa [Nat.card_Icc, show b + 1 - a = b - a + 1 by omega] at hlen
    · let b : AdmissibleTemperature ν := ⟨(β : ℝ), hb, hE⟩
      have hf := (strong_disorder_iff_normalized_free_energy_neg ν hm hs he d hd b
        Ω P ω hi hl).mp hStrong
      exact negative_normalized_free_energy_interval_overlap_probability_tendsto_zero
        ν hm hs he d hd b hf Ω P ω hi hl η hη
  · intro hm hs he hE hf
    exact expected_full_path_overlap_tendsto_zero_of_normalized_free_energy_eq_zero
      ν hm hs he d hd Ω P ω hi hl ⟨(β : ℝ), hb, hE⟩ hf
end
end LeanPractice.PathOverlap
