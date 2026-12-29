module

public import LeanPractice.PathOverlap.Internal.ScalingWeak.Limit
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Time sections of the collision event in the scaling argument of Remark 1.4. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace LeanPractice.PathOverlap.Internal.ScalingWeak

public section

universe u v

variable {d : ℕ}

/-- Two independent paths meet with positive probability at a fixed time exactly when
the common marginal has an atom. -/
theorem meet_at_pos_iff (Q : ProbabilityMeasure (Paths d)) (t : Icc (0 : ℝ) 1) :
    0 < ((Q : Measure (Paths d)).prod (Q : Measure (Paths d)))
      {p | p.1 t = p.2 t} ↔
    ∃ x : Fin d → ℝ, 0 < (Q : Measure (Paths d)) {γ | γ t = x} := by
  constructor
  · intro h
    by_contra hn
    apply h.ne'
    have hs : IsClosed {p : Paths d × Paths d | p.1 t = p.2 t} :=
      isClosed_eq (continuous_fst.eval continuous_const) (continuous_snd.eval continuous_const)
    apply Measure.measure_prod_null_of_ae_null hs.measurableSet
    refine Eventually.of_forall fun γ => ?_
    change (Q : Measure (Paths d)) {η | γ t = η t} = 0
    rw [show {η : Paths d | γ t = η t} = {η | η t = γ t} from
      Set.ext fun _ => eq_comm]
    exact nonpos_iff_eq_zero.1 (le_of_not_gt fun hγ => hn ⟨γ t, hγ⟩)
  · rintro ⟨x, hx⟩
    have hsub : ({γ : Paths d | γ t = x} ×ˢ {γ : Paths d | γ t = x}) ⊆
        {p | p.1 t = p.2 t} := fun _ hp => Eq.trans hp.1 (Eq.symm hp.2)
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.prod_prod]
    exact pos_iff_ne_zero.2 (mul_ne_zero hx.ne' hx.ne')

/-- Measurability follows from the measurable sections of the equality event, without
choosing a measurable location of an atom. -/
theorem measurableSet_atom_times (Q : ProbabilityMeasure (Paths d)) :
    MeasurableSet {t : Icc (0 : ℝ) 1 |
      ∃ x : Fin d → ℝ, 0 < (Q : Measure (Paths d)) {γ | γ t = x}} := by
  have hs : IsClosed {p : Icc (0 : ℝ) 1 × Paths d × Paths d | p.2.1 p.1 = p.2.2 p.1} :=
    isClosed_eq (continuous_snd.fst.eval continuous_fst) (continuous_snd.snd.eval continuous_fst)
  simp_rw [← meet_at_pos_iff Q]
  exact measurableSet_lt measurable_const (measurable_measure_prodMk_left
    (ν := (Q : Measure (Paths d)).prod (Q : Measure (Paths d))) hs.measurableSet)

/-- Positive meeting probability at uniform time forces a positive Lebesgue measure
of times with atomic marginals. -/
theorem volume_atom_times_pos (Q : ProbabilityMeasure (Paths d)) {m : ProbabilityMeasure ℝ}
    (hm : (m : Measure ℝ) = volume.restrict (Icc (0 : ℝ) 1)) (h : 0 < meetMass Q m) :
    0 < volume (Subtype.val '' {t : Icc (0 : ℝ) 1 |
      ∃ x : Fin d → ℝ, 0 < (Q : Measure (Paths d)) {γ | γ t = x}}) := by
  apply pos_iff_ne_zero.2
  intro hz
  apply h.ne'
  unfold meetMass
  rw [hm]
  apply Measure.measure_prod_null_of_ae_null (isClosed_meeting d).measurableSet
  apply (ae_restrict_iff' measurableSet_Icc).2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with r hr hr'
  change ((Q : Measure (Paths d)).prod (Q : Measure (Paths d)))
    {p | p.1 (projIcc 0 1 zero_le_one r) = p.2 (projIcc 0 1 zero_le_one r)} = 0
  rw [projIcc_of_mem zero_le_one hr']
  exact nonpos_iff_eq_zero.1 (le_of_not_gt fun hp =>
    hr ⟨⟨r, hr'⟩, (meet_at_pos_iff Q ⟨r, hr'⟩).1 hp, rfl⟩)

/-- Apply the uniform lower-tail bound to a subsequential limit, then take time sections.
Diffuse marginals at every positive time would leave just the null singleton at zero. -/
theorem transfer {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ProbabilityMeasure (Paths d)}
    {Q : Ω' → ProbabilityMeasure (Paths d)} {μ : ℕ → ProbabilityMeasure ℝ}
    {m : ProbabilityMeasure ℝ} (hm : (m : Measure ℝ) = volume.restrict (Icc (0 : ℝ) 1))
    (ht : Tendsto μ atTop (𝓝 m))
    (hlow : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ j in atTop, P.real {z | meetMass (X j z) (μ j) < ENNReal.ofReal δ} ≤ ε) :
    letI : MeasurableSpace (ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d → ℝ)) :=
      borel _
    letI : BorelSpace (ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d → ℝ)) := ⟨rfl⟩
    TendstoInDistribution X atTop Q (fun _ => P) P' →
    ∀ᵐ z ∂P',
      let times := {t : Set.Icc (0 : ℝ) 1 |
        ∃ x : Fin d → ℝ, 0 < (Q z : Measure C(Set.Icc (0 : ℝ) 1, Fin d → ℝ))
          {γ | γ t = x}}
      MeasurableSet times ∧ 0 < volume (Subtype.val '' times) ∧
        ∀ W : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d → ℝ),
          (∀ t : Set.Icc (0 : ℝ) 1, 0 < t.val → ∀ x : Fin d → ℝ,
            (W : Measure C(Set.Icc (0 : ℝ) 1, Fin d → ℝ)) {γ | γ t = x} = 0) →
          Q z ≠ W := by
  intro hX
  filter_upwards [meetMass_pos_ae ht hlow hX] with z hz
  have hpos := volume_atom_times_pos (Q z) hm hz
  refine ⟨measurableSet_atom_times (Q z), hpos, ?_⟩
  rintro _ hW rfl
  apply hpos.ne'
  refine measure_mono_null ?_ (measure_singleton (0 : ℝ))
  rintro _ ⟨t, ⟨x, hx⟩, rfl⟩
  exact le_antisymm (le_of_not_gt fun ht' => hx.ne' (hW t ht' x)) t.property.1

end

end LeanPractice.PathOverlap.Internal.ScalingWeak
