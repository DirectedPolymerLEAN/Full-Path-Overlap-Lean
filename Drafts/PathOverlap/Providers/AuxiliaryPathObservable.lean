module

public import LeanPractice.PathOverlap.AuxiliaryFreeEnergies
public import LeanPractice.PathOverlap.Frozen.Revised.AuxiliaryIntervalPartitionFunction
public import LeanPractice.PathOverlap.RevisedDefinitions
public import LeanPractice.PathOverlap.IntervalDisorder
public import Mathlib.Topology.Order.LeftRightNhds
import Drafts.PathOverlap.Frozen.AuxiliaryIntervalFreeEnergy
import LeanPractice.PathOverlap.Internal.AuxiliaryIntervalGibbs
import LeanPractice.PathOverlap.Internal.IntervalGibbsLimits
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem auxiliary_path_interval_observable_upper : (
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
    ∃! r : ℝ,
      Tendsto (fun t : ℝ => (f t - f 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 r) ∧
      ∀ (η₀ ε : ℝ), η₀ ∈ Ioc (0 : ℝ) 1 → 0 < ε →
      let excess (N : ℕ+) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
          (hb : b ≤ N.val) (z : Ω) : ℝ :=
        ∑ s : WalkSteps d N.val,
          polymerPathProbability hd b₀ (fun j => ω j z) N.val s *
            max (pathIntervalDisorderAverage hd
              (fun j => boundedDisorderObservable (ω j z)) a b ha hab hb s
              - r - ε) 0
      (∀ (N : ℕ+) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
          (hb : b ≤ N.val),
        η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) →
        Integrable (excess N a b ha hab hb) P) ∧
      Tendsto
        (fun N : ℕ+ => sSup {q : ℝ |
          ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
            η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧
            q = ∫ z, excess N a b ha hab hb z ∂P})
        atTop (𝓝 (0 : ℝ))
) :=
by
  intro ν _ hmean hsecond hexp d hd Ω _ P _ ω hi hl β b0 f
  have hs := auxiliaryFreeEnergy_spec hd ν hmean hsecond hexp Ω P ω hi hl β
  have hconv : ConvexOn ℝ univ f := hs.2.1
  let r := derivWithin f (Ioi 0) 0
  have hr : Tendsto (fun t : ℝ => (f t - f 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 r) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl _)).mp
      (hconv.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp only [interior_univ, mem_univ]))
    have heq : slope f 0 = (fun t : ℝ => (f t - f 0) / t) := by
      funext t
      simp only [slope_def_field, sub_zero]
    rw [heq] at h
    exact h
  refine ⟨r, ⟨hr, ?_⟩, ?_⟩
  · intro η ε hη hε excess
    constructor
    · intro N a b ha hab hb _hmacro
      exact integrable_polymer_auxiliary_interval_upper_excess hd P ω
        (fun j => (hl j).aemeasurable_fst) b0 a b ha hab hb r ε
    · have hν : Integrable id ν := integrable_disorder_id hexp
      have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      have hsec := hr.eventually (Iio_mem_nhds (lt_add_of_pos_right r (half_pos hε)))
      obtain ⟨t, ht, hst⟩ := (hpos.and hsec).exists
      let v := f t - f 0
      have hvc : v / t ≤ r + ε := by
        dsimp only [v]
        linarith only [hst, hε]
      let err (N : ℕ+) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val) :=
        ∫ z, |Real.log (auxiliaryIntervalPartitionFunction hd b0
          (fun j => ω j z) a b ha hab hb t / partitionFunction hd b0 (fun j => ω j z) N.val) /
          ((Finset.Icc a b).card : ℝ) - v| ∂P
      let u (N : ℕ+) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val) :=
        ∫ z, ∑ s : WalkSteps d N.val,
          polymerPathProbability hd b0 (fun j => ω j z) N.val s *
          max (pathIntervalDisorderAverage hd (fun j => boundedDisorderObservable (ω j z))
            a b ha hab hb s - (r + ε)) 0 ∂P
      have hR0 := LeanPractice.PathOverlap.auxiliary_interval_partition_log_ratio_tendsto_free_energy_difference
        ν hmean hsecond hexp d hd Ω P ω hi hl β t η hη
      have hR : Tendsto (fun N : ℕ+ => sSup {q : ℝ |
          ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
            η * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧ q = err N a b ha hab hb})
          atTop (𝓝 (0 : ℝ)) := hR0.2
      have hu : ∀ N a b ha hab hb, 0 ≤ u N a b ha hab hb := fun N a b ha hab hb =>
        integral_nonneg fun z => Finset.sum_nonneg fun s _ =>
          mul_nonneg (polymerPathProbability_pos hd b0 _ s).le (le_max_right _ _)
      have hbound : ∀ N a b ha hab hb, u N a b ha hab hb ≤ err N a b ha hab hb / t +
          Real.log 2 / (t * ((Finset.Icc a b).card : ℝ)) := fun N a b ha hab hb =>
        integral_polymer_auxiliary_interval_upper_excess_le_ratio_error hd ν P ω hν hl b0
          a b ha hab hb t ht (r + ε) v hvc
      have h := interval_sSup_limit_of_card_bound η hη t ht (Real.log 2)
        (Real.log_nonneg (by norm_num)) u err hu hbound hR
      simpa only [u, excess, sub_sub] using h
  · intro other hother
    exact tendsto_nhds_unique hother.1 hr

end
end LeanPractice.PathOverlap.Internal
