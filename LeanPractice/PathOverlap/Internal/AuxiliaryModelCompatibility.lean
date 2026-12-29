module

public import LeanPractice.PathOverlap.Internal.AuxiliaryFiniteVolumeAnalysis
public import LeanPractice.PathOverlap.Internal.AuxiliaryTransformedLaw
public import LeanPractice.PathOverlap.Internal.FiniteFreeEnergyCompatibility
public import LeanPractice.PathOverlap.Internal.ExpectedOverlapBounds
import Mathlib.Tactic.Ring

/-! Exact finite-model identities for the actual transformed disorder law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section
universe u

theorem auxiliary_overlap_integrable_and_bounds {d : ℕ} {Ω : Type u}
    [MeasurableSpace Ω] (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (β : ℝ≥0) (N : ℕ+) (t : ℝ) :
    Integrable (fun z => auxiliaryOverlap hd β (fun j => ω j z) N t) P ∧
      0 ≤ (∫ z, auxiliaryOverlap hd β (fun j => ω j z) N t ∂P) ∧
      (∫ z, auxiliaryOverlap hd β (fun j => ω j z) N t ∂P) ≤ 1 := by
  let φ : ℝ → ℝ := fun x => (β : ℝ) * x + t * boundedDisorderObservable x
  let μ := ν.map φ
  have hφ : Measurable φ := (continuous_auxiliary_site_energy β t).measurable
  let X j z := φ (ω j z)
  have hL (j : ℕ+ × LatticeSite d) : IdentDistrib (X j) id P μ :=
    identDistrib_comp_common_law P ν (ω j) (hLaw j) φ hφ
  exact expected_full_overlap_integrable_and_bounds hd μ P X hL 1 N

theorem auxiliary_overlap_eq_image_pilot {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (t : ℝ) (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) :
    let μ := ν.map (fun x => β.val * x + t * boundedDisorderObservable x)
    let γ : AdmissibleTemperature μ :=
      ⟨1, zero_lt_one, auxiliary_image_law_one_mem_integrableExpSet ν β t⟩
    auxiliaryOverlap hd ⟨β.val, β.property.1.le⟩ ω N t =
      fullPathOverlap hd μ γ
        (fun j => β.val * ω ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2) +
          t * boundedDisorderObservable (ω ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2)))
        N.val N.property := by
  intro μ γ
  exact expected_full_overlap_eq_pilot hd μ γ
    (fun j => β.val * ω j + t * boundedDisorderObservable (ω j)) N

theorem auxiliary_normalized_finite_free_energy_eq_image_pilot
    {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (hν : Integrable id ν) (N : ℕ+) (β : AdmissibleTemperature ν) (t : ℝ) :
    let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
    let φ : ℝ → ℝ := fun x => β.val * x + t * boundedDisorderObservable x
    let μ := ν.map φ
    let he := auxiliary_image_law_exponential_moment ν hexp b t
    let X (j : ℕ+ × LatticeSite d) (z : Ω) := φ (ω j z)
    let hlX (j : ℕ+ × LatticeSite d) :=
      identDistrib_comp_common_law P ν (ω j) (hl j) φ
        (continuous_auxiliary_site_energy β.val t).measurable
    let γ : AdmissibleTemperature μ :=
      ⟨1, zero_lt_one, auxiliary_image_law_one_mem_integrableExpSet ν β t⟩
    auxiliaryNormalizedFiniteFreeEnergy hd ν P ω hν hl N β t =
      finiteFreeEnergy hd μ P
        (fun j z => X ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2) z)
        he (fun j => hlX ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2)) N.val γ := by
  intro b φ μ he X hlX γ
  have hφ : Measurable φ := (continuous_auxiliary_site_energy β.val t).measurable
  have hiX : iIndepFun X P := hi.comp (fun _ => φ) (fun _ => hφ)
  have hEq : normalizedFiniteFreeEnergy hd μ P X he hiX hlX N γ =
      auxiliaryNormalizedFiniteFreeEnergy hd ν P ω hν hl N β t := by
    change originalFiniteFreeEnergy hd μ P X he hiX hlX N γ - cgf id μ 1 =
      auxiliaryFiniteFreeEnergy hd ν P ω hν hl N b t - auxiliaryAnnealedFreeEnergy ν β t
    rw [cgf_auxiliary_image_law_one ν β t]
    rfl
  exact hEq.symm.trans (normalizedFiniteFreeEnergy_eq_pilot hd μ P X he hiX hlX N γ)

theorem identDistrib_auxiliary_weight_of_image {Ω : Type u} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t : ℝ)
    (P : Measure Ω) (X : Ω → ℝ)
    (hX : IdentDistrib X id P
      (ν.map (fun x => β.val * x + t * boundedDisorderObservable x))) :
    IdentDistrib (fun z => Real.exp (X z - auxiliaryAnnealedFreeEnergy ν β t))
      (auxiliaryNormalizedWeight ν β t) P ν := by
  let φ : ℝ → ℝ := fun x => β.val * x + t * boundedDisorderObservable x
  have hφ : Measurable φ := (continuous_auxiliary_site_energy β.val t).measurable
  have hbase : IdentDistrib φ id ν (ν.map φ) :=
    ⟨hφ.aemeasurable, aemeasurable_id, by rw [Measure.map_id]⟩
  exact (hX.trans hbase.symm).comp
    ((measurable_id.sub_const (auxiliaryAnnealedFreeEnergy ν β t)).exp)

end
end LeanPractice.PathOverlap.Internal

