module

public import LeanPractice.PathOverlap.Internal.ScalingWeak.Meet
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Weak convergence of the path laws and positivity of the limiting meeting probability. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace LeanPractice.PathOverlap.Internal.ScalingWeak

public section

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Portmanteau with a moving deterministic parameter. Take open sets on which the event
holds simultaneously for all sufficiently late indices, then use continuity from below. -/
theorem measure_open_section_le {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace B] [OpensMeasurableSpace B] [HasOuterApproxClosed B]
    {a : ℕ → A} {b : A} {X : ℕ → Ω → B} {Q : Ω' → B}
    (ht : Tendsto a atTop (𝓝 b)) (hX : TendstoInDistribution X atTop Q (fun _ => P) P')
    {G : Set (A × B)} (hG : IsOpen G) {c : ℝ≥0∞}
    (hb : ∀ᶠ j in atTop, P {z | (a j, X j z) ∈ G} ≤ c) :
    P' {z | (b, Q z) ∈ G} ≤ c := by
  let U (n : ℕ) := interior {y | ∀ j ≥ n, (a j, y) ∈ G}
  have hsub : {z | (b, Q z) ∈ G} ⊆ ⋃ n, Q ⁻¹' U n := by
    intro z hz
    obtain ⟨s, hs, t, ht', hst⟩ := mem_nhds_prod_iff.mp (hG.mem_nhds hz)
    obtain ⟨n, hn⟩ := eventually_atTop.1 (ht.eventually hs)
    refine mem_iUnion.2 ⟨n, mem_interior_iff_mem_nhds.2 ?_⟩
    exact mem_of_superset ht' fun y hy j hj => hst ⟨hn j hj, hy⟩
  have hmono : Monotone (fun n => Q ⁻¹' U n) := by
    intro n m hnm
    exact preimage_mono (interior_mono fun y hy j hj => hy j (hnm.trans hj))
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  have hopen : IsOpen (U n) := isOpen_interior
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable_limit hopen.measurableSet]
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hX.tendsto hopen).trans ?_
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [hb, eventually_ge_atTop n] with j hj hnj
  change P.map (X j) (U n) ≤ c
  rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable j) hopen.measurableSet]
  refine (measure_mono ?_).trans hj
  intro z hz
  have h : X j z ∈ U n := hz
  exact interior_subset h j hnj

variable {d : ℕ}

/-- Evaluation at the same time on two continuous paths gives a closed equality event. -/
theorem isClosed_meeting (d : ℕ) :
    IsClosed {p : ℝ × Paths d × Paths d |
      p.2.1 (projIcc 0 1 zero_le_one p.1) = p.2.2 (projIcc 0 1 zero_le_one p.1)} := by
  exact isClosed_eq (continuous_snd.fst.eval (continuous_projIcc.comp continuous_fst))
    (continuous_snd.snd.eval (continuous_projIcc.comp continuous_fst))

/-- A strict upper bound on meeting probability defines an open set of time and path laws. -/
theorem isOpen_meetMass_lt (d : ℕ) (δ : ℝ≥0∞) :
    IsOpen {p : ProbabilityMeasure ℝ × ProbabilityMeasure (Paths d) |
      meetMass p.2 p.1 < δ} := by
  have hc : Continuous (fun p : ProbabilityMeasure ℝ × ProbabilityMeasure (Paths d) =>
      p.1.prod (p.2.prod p.2)) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_fst.prodMk
      (ProbabilityMeasure.continuous_prod.comp (continuous_snd.prodMk continuous_snd)))
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (hc.tendsto p) (isClosed_meeting d)
  exact eventually_lt_of_limsup_lt (hlim.trans_lt hp)

/-- The lower tail estimate is uniform at late indices for each fixed error tolerance.
Consequently the limiting meeting probability vanishes only on a null event. -/
theorem meetMass_pos_ae {X : ℕ → Ω → ProbabilityMeasure (Paths d)}
    {Q : Ω' → ProbabilityMeasure (Paths d)} {μ : ℕ → ProbabilityMeasure ℝ}
    {m : ProbabilityMeasure ℝ} (ht : Tendsto μ atTop (𝓝 m))
    (hlow : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ j in atTop, P.real {z | meetMass (X j z) (μ j) < ENNReal.ofReal δ} ≤ ε) :
    letI : MeasurableSpace (ProbabilityMeasure (Paths d)) := borel _
    letI : BorelSpace (ProbabilityMeasure (Paths d)) := ⟨rfl⟩
    TendstoInDistribution X atTop Q (fun _ => P) P' →
    ∀ᵐ z ∂P', 0 < meetMass (Q z) m := by
  let : MeasurableSpace (ProbabilityMeasure (Paths d)) := borel _
  let : BorelSpace (ProbabilityMeasure (Paths d)) := ⟨rfl⟩
  intro hX
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
  rw [zero_add]
  obtain ⟨δ, hδ, hb⟩ := hlow ε hε
  apply ENNReal.toReal_le_of_le_ofReal hε.le
  refine le_trans (b := P' {z | meetMass (Q z) m < ENNReal.ofReal δ}) ?_ ?_
  · exact measure_mono fun z hz => (le_of_not_gt hz).trans_lt (ENNReal.ofReal_pos.2 hδ)
  refine measure_open_section_le ht hX (isOpen_meetMass_lt d (ENNReal.ofReal δ)) ?_
  filter_upwards [hb] with j hj
  exact (ofReal_measureReal (measure_ne_top P _)).symm.trans_le (ENNReal.ofReal_le_ofReal hj)

end

end LeanPractice.PathOverlap.Internal.ScalingWeak
