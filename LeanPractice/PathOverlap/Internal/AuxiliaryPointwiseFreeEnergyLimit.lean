module

public import LeanPractice.PathOverlap.Internal.GeneralLawFreeEnergyLimit
public import LeanPractice.PathOverlap.Internal.AuxiliaryFiniteVolumeAnalysis
public import LeanPractice.PathOverlap.Internal.AuxiliaryTransformedLaw

/-! The auxiliary free-energy limit at a fixed perturbation coefficient. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem exists_unique_auxiliary_free_energy_limit_at {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (β : AdmissibleTemperature ν) (t : ℝ) :
    let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
    let hν : Integrable id ν := integrable_disorder_id hexp
    let H (N : ℕ+) (z : Ω) :=
      Real.log (auxiliaryPartitionFunction hd b (fun j => ω j z) N.val t) / (N.val : ℝ)
    let fN (N : ℕ+) := auxiliaryFiniteFreeEnergy hd ν P ω hν hl N b t
    ∃! f : ℝ,
      Tendsto fN atTop (𝓝 f) ∧
      (∀ᵐ z ∂P, Tendsto (fun N : ℕ+ => H N z) atTop (𝓝 f)) ∧
      (∀ N : ℕ+, Integrable (fun z => |H N z - f|) P) ∧
      Tendsto (fun N : ℕ+ => ∫ z, |H N z - f| ∂P) atTop (𝓝 (0 : ℝ)) ∧
      f ≤ auxiliaryAnnealedFreeEnergy ν β t := by
  intro b hν H fN
  let φ (x : ℝ) := (b : ℝ) * x + t * boundedDisorderObservable x
  let μ : Measure ℝ := ν.map φ
  let X (j : ℕ+ × LatticeSite d) (z : Ω) := φ (ω j z)
  have hφ : Measurable φ := (continuous_auxiliary_site_energy (b : ℝ) t).measurable
  have hX : iIndepFun X P := hi.comp (fun _ => φ) (fun _ => hφ)
  have hL (j : ℕ+ × LatticeSite d) : IdentDistrib (X j) id P μ :=
    identDistrib_comp_common_law P ν (ω j) (hl j) φ hφ
  have he : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) μ :=
    auxiliary_image_law_exponential_moment ν hexp b t
  let γ : AdmissibleTemperature μ :=
    ⟨1, zero_lt_one, auxiliary_image_law_one_mem_integrableExpSet ν β t⟩
  have hFE (N : ℕ+) : originalFiniteFreeEnergy hd μ P X he hX hL N γ = fN N := by
    rfl
  obtain ⟨f, hf, _⟩ := exists_unique_free_energy_limit_general hd μ he Ω P X hX hL γ
  have hdet : Tendsto fN atTop (𝓝 f) := by
    simpa only [hFE] using hf.1
  have hAe : ∀ᵐ z ∂P, Tendsto (fun N : ℕ+ => H N z) atTop (𝓝 f) := hf.2.1
  have hInt (N : ℕ+) : Integrable (fun z => |H N z - f|) P := hf.2.2.1 N
  have hL1 : Tendsto (fun N : ℕ+ => ∫ z, |H N z - f| ∂P) atTop (𝓝 (0 : ℝ)) :=
    hf.2.2.2.1
  have hUp : f ≤ auxiliaryAnnealedFreeEnergy ν β t :=
    hf.2.2.2.2.2.2.trans_eq (cgf_auxiliary_image_law_one ν β t)
  refine ⟨f, ⟨hdet, hAe, hInt, hL1, hUp⟩, ?_⟩
  intro g hg
  exact tendsto_nhds_unique hg.1 hdet

end
end LeanPractice.PathOverlap.Internal
