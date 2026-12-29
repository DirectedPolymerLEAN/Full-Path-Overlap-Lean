module

public import LeanPractice.PathOverlap.AuxiliaryFreeEnergies
public import LeanPractice.PathOverlap.Frozen.Revised.AuxiliaryIntervalPartitionFunction
public import LeanPractice.PathOverlap.RevisedDefinitions
public import LeanPractice.PathOverlap.IntervalDisorder
public import Mathlib.Topology.Order.LeftRightNhds
import LeanPractice.PathOverlap.Internal.AuxiliaryIntervalLimits

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem auxiliary_interval_partition_log_ratio_tendsto_free_energy_difference : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0)
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (d : ℕ) (hd : 0 < d)
    (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (_hIndep : iIndepFun ω P)
    (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (β : AdmissibleTemperature ν),
    let b₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
    let f : ℝ → ℝ := auxiliaryFreeEnergy hd ν hmean hsecond hexp β
    ∀ (t η₀ : ℝ), η₀ ∈ Ioc (0 : ℝ) 1 →
    let error (N : ℕ+) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
        (hb : b ≤ N.val) (z : Ω) : ℝ :=
      |Real.log
          (auxiliaryIntervalPartitionFunction (N := N.val) hd b₀
              (fun j => ω j z) a b ha hab hb t /
            partitionFunction hd b₀ (fun j => ω j z) N.val) /
          ((Finset.Icc a b).card : ℝ) - (f t - f 0)|
    (∀ (N : ℕ+) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
        (hb : b ≤ N.val),
      η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) →
      Integrable (error N a b ha hab hb) P) ∧
    Tendsto
      (fun N : ℕ+ => sSup {q : ℝ |
        ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
          η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧
          q = ∫ z, error N a b ha hab hb z ∂P})
      atTop (𝓝 (0 : ℝ))
) :=
by
  intro ν _ hmean hsecond hexp d hd Ω _ P ωProb ω hi hl β b0 f t η hη error
  have hν : Integrable id ν := integrable_disorder_id hexp
  refine ⟨?_, ?_⟩
  · intro N a b ha hab hb _hmacro
    exact integrable_auxiliary_interval_log_ratio_error hd ν P ω hν hl b0 a b ha hab hb t (f t - f 0)
  · let Ω0 := (ℕ+ × LatticeSite d) → ℝ
    let P0 : Measure Ω0 := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
    let X0 : (ℕ+ × LatticeSite d) → Ω0 → ℝ := fun j z => z j
    have hi0 : iIndepFun X0 P0 := canonical_disorder_iIndepFun d ν
    have hl0 : ∀ j, IdentDistrib (X0 j) id P0 ν := canonical_disorder_identDistrib d ν
    have h0 := auxiliary_interval_log_ratio_limit_of_measurable_iid hd ν hmean hsecond hexp P0 X0
      (fun j => measurable_pi_apply j) hi0 hl0 β t η hη
    apply h0.congr'
    exact Eventually.of_forall fun N => by
      apply congrArg sSup
      have hE (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val) :
          (∫ z, |Real.log (auxiliaryIntervalPartitionFunction hd b0
            (fun j => X0 j z) a b ha hab hb t /
            partitionFunction hd b0 (fun j => X0 j z) N.val) /
            ((Finset.Icc a b).card : ℝ) - (f t - f 0)| ∂P0) =
            ∫ z, error N a b ha hab hb z ∂P :=
        integral_auxiliary_interval_log_ratio_error_eq_of_iid_law hd ν P0 P X0 ω
          hi0 hi hl0 hl b0 a b ha hab hb t (f t - f 0)
      ext q
      constructor
      · rintro ⟨a, b, ha, hab, hb, hmacro, hq⟩
        exact ⟨a, b, ha, hab, hb, hmacro, hq.trans (hE a b ha hab hb)⟩
      · rintro ⟨a, b, ha, hab, hb, hmacro, hq⟩
        exact ⟨a, b, ha, hab, hb, hmacro, hq.trans (hE a b ha hab hb).symm⟩

end
end LeanPractice.PathOverlap.Internal
