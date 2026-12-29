module

public import LeanPractice.PathOverlap.Frozen.Revised.AuxiliaryNormalizedFreeEnergy
import LeanPractice.PathOverlap.Internal.AuxiliaryFiniteVolumeAnalysis

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

/-- The common auxiliary limit in every iid realization. -/
theorem Internal.auxiliaryFreeEnergy_spec_proof : (
∀ {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (_hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (β : AdmissibleTemperature ν),
    let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
    let hν : Integrable id ν := Internal.integrable_disorder_id hexp
    let f := auxiliaryFreeEnergy hd ν hmean hsecond hexp β
    let F := auxiliaryNormalizedFreeEnergy hd ν hmean hsecond hexp β
    let H (N : ℕ+) (t : ℝ) (z : Ω) : ℝ :=
      Real.log (auxiliaryPartitionFunction hd b (fun j => ω j z) N.val t) /
        (N.val : ℝ)
    let fN (N : ℕ+) (t : ℝ) : ℝ :=
      auxiliaryFiniteFreeEnergy hd ν P ω hν hLaw N b t
    (∀ t : ℝ,
      Tendsto (fun N : ℕ+ => fN N t) atTop (𝓝 (f t)) ∧
      (∀ᵐ z ∂P, Tendsto (fun N : ℕ+ => H N t z) atTop (𝓝 (f t))) ∧
      (∀ N : ℕ+, Integrable (fun z => |H N t z - f t|) P) ∧
      Tendsto (fun N : ℕ+ => ∫ z, |H N t z - f t| ∂P) atTop (𝓝 (0 : ℝ))) ∧
    ConvexOn ℝ Set.univ f ∧
    LipschitzWith 1 f ∧
    (∀ t : ℝ, F t ≤ 0) ∧
    F 0 = normalizedFreeEnergy hd ν hmean hsecond hexp β ∧
    (∀ g : ℝ → ℝ,
      (∀ t : ℝ, Tendsto (fun N : ℕ+ => fN N t) atTop (𝓝 (g t))) → g = f)
) := by
  classical
  intro d hd ν _ hmean hsecond hexp Ω _ P _ ω hi hl β b hν f F H fN
  let Ω₀ := (ℕ+ × LatticeSite d) → ℝ
  let P₀ : Measure Ω₀ := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let ω₀ (j : ℕ+ × LatticeSite d) (η : Ω₀) := η j
  have hcan (t : ℝ) :
      Tendsto (fun N : ℕ+ => auxiliaryFiniteFreeEnergy hd ν P₀ ω₀ hν
        (Internal.canonical_disorder_identDistrib d ν) N b t) atTop (𝓝 (f t)) :=
    ((Classical.choose_spec (exists_unique_auxiliary_free_energy_limit hd ν hmean
      hsecond hexp Ω₀ P₀ ω₀ (Internal.canonical_disorder_iIndepFun d ν)
      (Internal.canonical_disorder_identDistrib d ν) β)).1.1 t).1
  obtain ⟨g, hg, _⟩ := exists_unique_auxiliary_free_energy_limit hd ν hmean hsecond
    hexp Ω P ω hi hl β
  have hgf : g = f := by
    funext t
    have hN (N : ℕ+) : fN N t = auxiliaryFiniteFreeEnergy hd ν P₀ ω₀ hν
        (Internal.canonical_disorder_identDistrib d ν) N b t :=
      Internal.auxiliaryFiniteFreeEnergy_eq_of_iid_law hd ν hν P P₀ ω ω₀ hi
        (Internal.canonical_disorder_iIndepFun d ν) hl
        (Internal.canonical_disorder_identDistrib d ν) N b t
    exact tendsto_nhds_unique (hg.1 t).1
      ((hcan t).congr' (Eventually.of_forall fun N => (hN N).symm))
  rw [hgf] at hg
  refine ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2, ?_⟩
  intro g hglim
  funext t
  exact tendsto_nhds_unique (hglim t) (hg.1 t).1


end
end LeanPractice.PathOverlap
