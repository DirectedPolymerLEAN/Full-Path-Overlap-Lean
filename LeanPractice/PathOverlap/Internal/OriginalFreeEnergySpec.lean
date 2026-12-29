module

public import LeanPractice.PathOverlap.Frozen.Revised.OriginalFreeEnergy
import Drafts.PathOverlap.Frozen.OriginalFreeEnergyLimit
import Drafts.PathOverlap.Frozen.FiniteFreeEnergyBoundsAndSuperadditivity

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

/-- The original free energy is the common deterministic, almost-sure and L1
limit in every iid realization, with its bounds and uniqueness. -/
theorem Internal.originalFreeEnergy_spec_proof {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (β : AdmissibleTemperature ν) :
    let f := originalFreeEnergy hd ν hmean hsecond hexp β
    let fN (N : ℕ+) := originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β
    let H (N : ℕ+) (z : Ω) := Real.log (partitionFunction hd
      (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) (fun j => ω j z) N.val) / (N.val : ℝ)
    Tendsto fN atTop (𝓝 f) ∧
      (∀ᵐ z ∂P, Tendsto (fun N => H N z) atTop (𝓝 f)) ∧
      (∀ N : ℕ+, Integrable (fun z => |H N z - f|) P) ∧
      Tendsto (fun N : ℕ+ => ∫ z, |H N z - f| ∂P) atTop (𝓝 (0 : ℝ)) ∧
      (∀ N : ℕ+, 0 ≤ fN N ∧ fN N ≤ f) ∧ 0 ≤ f ∧ f ≤ cgf id ν β.val ∧
      (∀ g : ℝ, Tendsto fN atTop (𝓝 g) → g = f) := by
  let Ω₀ := (ℕ+ × LatticeSite d) → ℝ
  let P₀ : Measure Ω₀ := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let ω₀ : (ℕ+ × LatticeSite d) → Ω₀ → ℝ := fun j η => η j
  have hc := (Classical.choose_spec
    (Internal.exists_unique_canonical_free_energy_limit hd ν hmean hsecond hexp β)).1
  obtain ⟨g, hg, _⟩ := exists_unique_original_free_energy_limit
    ν hmean hsecond hexp d hd Ω P ω hIndep hLaw β
  have htc : Tendsto (fun N : ℕ+ => originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β)
      atTop (𝓝 (originalFreeEnergy hd ν hmean hsecond hexp β)) := by
    apply hc.1.congr'
    exact Eventually.of_forall fun N =>
      Internal.originalFiniteFreeEnergy_eq_of_iid_law hd ν hexp P₀ P ω₀ ω
        (Internal.canonical_disorder_iIndepFun d ν) hIndep
        (Internal.canonical_disorder_identDistrib d ν) hLaw N β
  have heq : g = originalFreeEnergy hd ν hmean hsecond hexp β := tendsto_nhds_unique hg.1 htc
  rcases hg with ⟨ht, hAe, hI, hL1, hBd, hlo, hhi⟩
  have hfinite := original_finite_free_energy_bounds_and_superadditivity
    ν hmean hsecond hexp d hd Ω P ω hIndep hLaw β
  refine ⟨htc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [heq] using hAe
  · simpa only [heq] using hI
  · simpa only [heq] using hL1
  · intro N
    exact ⟨(hfinite.1 N).1, (hBd N).trans_eq heq⟩
  · simpa only [heq] using hlo
  · simpa only [heq] using hhi
  · intro q hq
    exact tendsto_nhds_unique hq htc

end
end LeanPractice.PathOverlap
