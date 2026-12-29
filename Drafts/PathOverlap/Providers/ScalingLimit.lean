module

public import LeanPractice.PathOverlap.Frozen.Revised.RescaledPolymerPathLaw
import LeanPractice.PathOverlap.Internal.ScalingDiscrete.Mass
import LeanPractice.PathOverlap.Internal.ScalingWeak.Transfer
import Drafts.PathOverlap.Frozen.FullPathOverlap

public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt
public import LeanPractice.PathOverlap.Frozen.Revised.PolymerPathProbability
public import LeanPractice.PathOverlap.Frozen.Revised.AnnealedFreeEnergy
public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
public import LeanPractice.PathOverlap.Internal.FinitePartition
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.ContinuousMap.Compact

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace LeanPractice.PathOverlap
public section
open Internal.ScalingDiscrete Internal.ScalingWeak

theorem Internal.scaling_limit_has_atomic_marginals : (
∀ (d : ℕ) (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (β : ℝ≥0) (_hβ : 0 < β),
  (annealedFreeEnergy ν β = ⊤ ∨
    (∫ x : ℝ, x ∂ν) = 0 ∧ (∫ x : ℝ, x ^ 2 ∂ν) = 1 ∧
    (∃ t : ℝ, 0 < t ∧ Integrable (fun x : ℝ => Real.exp (t * |x|)) ν) ∧
    ∃ hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν,
      StrongDisorder hd ν β hExp P ω) →
  ∀ (a : ℕ+ → {r : ℝ // 0 < r}) (_ha : Tendsto (fun N => (a N).val) atTop atTop)
    (n : ℕ → ℕ+) (_hn : StrictMono n)
    (Ω' : Type v) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Q : Ω' → ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d → ℝ)),
    letI : MeasurableSpace (ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d → ℝ)) :=
      borel _
    letI : BorelSpace (ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d → ℝ)) := ⟨rfl⟩
    TendstoInDistribution
      (fun j z => rescaledPolymerPathLaw hd β (fun k => ω k z) (n j).val (a (n j)))
      atTop Q (fun _ => P) P' →
    ∀ᵐ z ∂P',
      let times := {t : Set.Icc (0 : ℝ) 1 |
        ∃ x : Fin d → ℝ, 0 < (Q z : Measure C(Set.Icc (0 : ℝ) 1, Fin d → ℝ))
          {γ | γ t = x}}
      MeasurableSet times ∧ 0 < volume (Subtype.val '' times) ∧
        ∀ W : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d → ℝ),
          (∀ t : Set.Icc (0 : ℝ) 1, 0 < t.val → ∀ x : Fin d → ℝ,
            (W : Measure C(Set.Icc (0 : ℝ) 1, Fin d → ℝ)) {γ | γ t = x} = 0) →
          Q z ≠ W
) := by
  intro d hd ν _ Ω _ P _ ω hi hl β hb h a _ha n hn Ω' _ P' _ Q
  let : MeasurableSpace (ProbabilityMeasure (Paths d)) := borel _
  let : BorelSpace (ProbabilityMeasure (Paths d)) := ⟨rfl⟩
  intro hX
  refine transfer (m := unitTime) rfl (tendsto_grid hn) ?_ hX
  intro ε hε
  have hfull := (full_path_overlap d hd ν Ω P ω hi hl β hb).1 h 1
    ⟨zero_lt_one, le_rfl⟩
  obtain ⟨δ, hδ, hsmall⟩ := (eventually_mem_nhdsWithin.and
    (hfull.eventually (eventually_lt_nhds hε))).exists
  have hbound := eventually_lt_of_limsup_lt hsmall (by
    refine ⟨1, eventually_map.2 (Eventually.of_forall ?_)⟩
    intro N
    exact (measureReal_mono (μ := P) (subset_univ _)).trans (by simp [Measure.real]))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [(subsequence hn).eventually hbound] with j hj
  refine le_trans (measureReal_mono (μ := P) ?_ (measure_ne_top _ _)) hj.le
  intro z hz
  refine ⟨1, (n j).val, le_rfl, (n j).property, le_rfl, ?_, ?_⟩
  · rw [Nat.card_Icc, Nat.add_sub_cancel, one_mul]
  · by_contra! hlt
    have bound := (ENNReal.ofReal_le_ofReal hlt.le).trans
      (overlap_le_meet hd β (fun k => ω k z) (n j) (a (n j)))
    exact (not_lt_of_ge bound) hz

end
end LeanPractice.PathOverlap
