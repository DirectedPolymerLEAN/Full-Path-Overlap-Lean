module

public import LeanPractice.PathOverlap.Internal.IidFreeEnergy
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Drafts.PathOverlap.Frozen.OriginalFreeEnergyLimit

/-! The proved limit theorem on the canonical iid product probability space. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal

public section

theorem exists_unique_canonical_free_energy_limit {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) :
    let Ω := (ℕ+ × LatticeSite d) → ℝ
    let P : Measure Ω := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
    let ω : (ℕ+ × LatticeSite d) → Ω → ℝ := fun j η => η j
    let fN (N : ℕ+) := originalFiniteFreeEnergy hd ν P ω hexp
      (canonical_disorder_iIndepFun d ν) (canonical_disorder_identDistrib d ν) N β
    let H (N : ℕ+) (η : Ω) := Real.log (partitionFunction hd
      (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) η N.val) / (N.val : ℝ)
    ∃! f : ℝ,
      Tendsto fN atTop (𝓝 f) ∧
      (∀ᵐ η ∂P, Tendsto (fun N => H N η) atTop (𝓝 f)) ∧
      (∀ N : ℕ+, Integrable (fun η => |H N η - f|) P) ∧
      Tendsto (fun N : ℕ+ => ∫ η, |H N η - f| ∂P) atTop (𝓝 (0 : ℝ)) ∧
      (∀ N : ℕ+, fN N ≤ f) ∧ 0 ≤ f ∧ f ≤ cgf id ν β.val := by
  exact LeanPractice.PathOverlap.exists_unique_original_free_energy_limit
    ν hmean hsecond hexp d hd ((ℕ+ × LatticeSite d) → ℝ)
    (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) (fun j η => η j)
    (canonical_disorder_iIndepFun d ν) (canonical_disorder_identDistrib d ν) β

end
end LeanPractice.PathOverlap.Internal
