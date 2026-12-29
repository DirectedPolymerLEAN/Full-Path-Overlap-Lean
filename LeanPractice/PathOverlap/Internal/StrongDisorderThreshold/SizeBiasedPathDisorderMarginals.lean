module

public import LeanPractice.PathOverlap.Frozen.StrongDisorder.SizeBiasedPathDisorderMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.SizeBiasedPathDisorderWeights
import Drafts.PathOverlap.Frozen.SizeBiasedDisorderMeasureSpec
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Marginals of the finite-horizon joint path/disorder measure

The disorder marginal follows by finite measure algebra for arbitrary base
measures and AE measurable coordinates. The path marginal uses the proved
normalization of each actual iid physical time-site tilt. These identities do
not assert independence of the path and disorder, or describe an infinite spine.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem sizeBiasedPathDisorderMeasure_map_snd_core : (
∀ (d : ℕ) (hd : 0 < d)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
  (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, AEMeasurable (ω j) P) (N : ℕ),
  Measure.map Prod.snd
      (sizeBiasedPathDisorderMeasure hd ν β hExp P ω hMeas N) =
    sizeBiasedDisorderMeasure hd ν β hExp P ω hMeas N
) := by
  intro d hd ν _ β hExp Ω _ P ω hMeas N
  have hweight (s : WalkSteps d N) : AEMeasurable (fun z => ENNReal.ofReal
      (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
        polymerPathWeight hd β (fun j => ω j z) s)) P :=
    (aemeasurable_normalized_path_weight hd ν β hExp P ω hMeas s).ennreal_ofReal
  rw [← Measure.mapₗ_apply_of_measurable measurable_snd]
  change (Measure.mapₗ Prod.snd)
    ((ENNReal.ofReal ((2 * (d : ℝ)) ^ N))⁻¹ •
      ∑ s : WalkSteps d N,
        Measure.map (fun z : Ω => (s, z)) (P.withDensity (fun z => ENNReal.ofReal
          (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
            polymerPathWeight hd β (fun j => ω j z) s)))) = _
  rw [map_smul, map_sum]
  have hprojection (s : WalkSteps d N) :
      Measure.map Prod.snd
        (Measure.map (fun z : Ω => (s, z)) (P.withDensity (fun z => ENNReal.ofReal
          (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
            polymerPathWeight hd β (fun j => ω j z) s)))) =
        P.withDensity (fun z => ENNReal.ofReal
          (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
            polymerPathWeight hd β (fun j => ω j z) s)) := by
    rw [Measure.map_map measurable_snd (show Measurable (fun z : Ω => (s, z)) from
      measurable_const.prodMk measurable_id)]
    exact Measure.map_id
  simp only [Measure.mapₗ_apply_of_measurable measurable_snd, hprojection]
  apply Measure.ext
  intro A hA
  rw [Measure.smul_apply, Measure.finsetSum_apply,
    sizeBiasedDisorderMeasure, withDensity_apply _ hA]
  simp only [withDensity_apply _ hA, smul_eq_mul]
  symm
  calc
    (∫⁻ z in A, ENNReal.ofReal
      (normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N) ∂P) =
        ∫⁻ z in A, (ENNReal.ofReal ((2 * (d : ℝ)) ^ N))⁻¹ *
          ∑ s : WalkSteps d N, ENNReal.ofReal
            (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
              polymerPathWeight hd β (fun j => ω j z) s) ∂P := by
      congr 1
      funext z
      exact normalizedPartitionFunction_ofReal_eq_average_path_weight hd ν β hExp _
    _ = _ := by
      have hsum : AEMeasurable (fun z => ∑ s : WalkSteps d N, ENNReal.ofReal
          (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
            polymerPathWeight hd β (fun j => ω j z) s)) (P.restrict A) := by
        exact Finset.aemeasurable_fun_sum Finset.univ (fun s _ => (hweight s).restrict)
      rw [lintegral_const_mul'' _ hsum,
        lintegral_finsetSum' _ (fun s _ => (hweight s).restrict)]

theorem sizeBiasedPathDisorderMeasure_spec_core : (
∀ (d : ℕ) (hd : 0 < d)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ),
  let J : Measure (WalkSteps d N × Ω) :=
    sizeBiasedPathDisorderMeasure hd ν β hExp P ω
      (fun j => (hLaw j).aemeasurable_fst) N
  IsProbabilityMeasure J ∧
    Measure.map Prod.fst J =
      (ENNReal.ofReal ((2 * (d : ℝ)) ^ N))⁻¹ •
        ∑ s : WalkSteps d N, Measure.dirac s
) := by
  intro d hd ν _ β hExp Ω _ P _ ω hIndep hLaw N
  dsimp only
  constructor
  · have : IsProbabilityMeasure
        (Measure.map Prod.snd (sizeBiasedPathDisorderMeasure hd ν β hExp P ω
          (fun j => (hLaw j).aemeasurable_fst) N)) := by
      rw [sizeBiasedPathDisorderMeasure_map_snd_core]
      exact (LeanPractice.PathOverlap.sizeBiasedDisorderMeasure_spec
        d hd ν β hExp Ω P ω hIndep hLaw N).1
    exact Measure.isProbabilityMeasure_of_map measurable_snd.aemeasurable
  · rw [← Measure.mapₗ_apply_of_measurable measurable_fst]
    change (Measure.mapₗ Prod.fst)
      ((ENNReal.ofReal ((2 * (d : ℝ)) ^ N))⁻¹ •
        ∑ s : WalkSteps d N,
          Measure.map (fun z : Ω => (s, z)) (P.withDensity (fun z => ENNReal.ofReal
            (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
              polymerPathWeight hd β (fun j => ω j z) s)))) = _
    rw [map_smul, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [Measure.mapₗ_apply_of_measurable measurable_fst,
      Measure.map_map measurable_fst (show Measurable (fun z : Ω => (s, z)) from
        measurable_const.prodMk measurable_id)]
    change Measure.map (fun _ : Ω => s) _ = _
    have := isProbabilityMeasure_withDensity_normalized_path_weight
      hd ν β hExp P ω hIndep hLaw s
    rw [Measure.map_const, measure_univ, one_smul]

end
end LeanPractice.PathOverlap.Internal
