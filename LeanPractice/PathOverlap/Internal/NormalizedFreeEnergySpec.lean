module

public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergy
public import LeanPractice.PathOverlap.Frozen.Revised.OriginalFreeEnergySpec
import LeanPractice.PathOverlap.Internal.FreeEnergyNormalization
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

/-- The normalized free energy has the corresponding limits in every iid
realization, with its bounds and uniqueness. -/
theorem Internal.normalizedFreeEnergy_spec_proof {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (β : AdmissibleTemperature ν) :
    let F := normalizedFreeEnergy hd ν hmean hsecond hexp β
    let FN (N : ℕ+) := normalizedFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β
    let H (N : ℕ+) (z : Ω) := Real.log
      (Real.exp (-(N.val : ℝ) * cgf id ν β.val) * partitionFunction hd
        (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) (fun j => ω j z) N.val) / (N.val : ℝ)
    Tendsto FN atTop (𝓝 F) ∧
      (∀ᵐ z ∂P, Tendsto (fun N => H N z) atTop (𝓝 F)) ∧
      (∀ N : ℕ+, Integrable (fun z => |H N z - F|) P) ∧
      Tendsto (fun N : ℕ+ => ∫ z, |H N z - F| ∂P) atTop (𝓝 (0 : ℝ)) ∧
      (∀ N : ℕ+, -cgf id ν β.val ≤ FN N ∧ FN N ≤ F) ∧
      -cgf id ν β.val ≤ F ∧ F ≤ 0 ∧
      (∀ g : ℝ, Tendsto FN atTop (𝓝 g) → g = F) := by
  let f := originalFreeEnergy hd ν hmean hsecond hexp β
  let l : ℝ := cgf id ν β.val
  let H (N : ℕ+) (z : Ω) := Real.log (partitionFunction hd
    (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) (fun j => ω j z) N.val) / (N.val : ℝ)
  obtain ⟨ht, hAe, hI, hL1, hBd, hlo, hhi, _⟩ :=
    originalFreeEnergy_spec hd ν hmean hsecond hexp Ω P ω hIndep hLaw β
  let K (N : ℕ+) (z : Ω) := Real.log
    (Real.exp (-(N.val : ℝ) * l) * partitionFunction hd
      (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) (fun j => ω j z) N.val) / (N.val : ℝ)
  have hNorm (N : ℕ+) (z : Ω) : K N z = H N z - l :=
    Internal.log_normalized_partition hd _ (fun j => ω j z) N l
  have htF : Tendsto (fun N : ℕ+ => normalizedFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β)
      atTop (𝓝 (normalizedFreeEnergy hd ν hmean hsecond hexp β)) := ht.sub_const l
  have hErr (N : ℕ+) : (fun z => |(H N z - l) - (f - l)|) = fun z => |H N z - f| := by
    funext z
    congr 1
    ring
  have hFullErr (N : ℕ+) : (fun z => |K N z - (f - l)|) = fun z => |H N z - f| := by
    funext z
    exact (congrArg (fun r : ℝ => |r - (f - l)|) (hNorm N z)).trans (congrFun (hErr N) z)
  refine ⟨htF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hAe.mono fun z hz => (hz.sub_const l).congr'
      (Eventually.of_forall fun N => (hNorm N z).symm)
  · intro N
    exact (hI N).congr (Eventually.of_forall fun z => (congrFun (hFullErr N) z).symm)
  · apply hL1.congr'
    exact Eventually.of_forall fun N => integral_congr_ae
      (Eventually.of_forall fun z => (congrFun (hFullErr N) z).symm)
  · intro N
    constructor
    · have h := (hBd N).1
      change -l ≤ originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β - l
      linarith only [h]
    · exact sub_le_sub (hBd N).2 le_rfl
  · change -l ≤ f - l
    linarith only [hlo]
  · exact sub_nonpos.mpr hhi
  · intro g hg
    exact tendsto_nhds_unique hg htF

end
end LeanPractice.PathOverlap
