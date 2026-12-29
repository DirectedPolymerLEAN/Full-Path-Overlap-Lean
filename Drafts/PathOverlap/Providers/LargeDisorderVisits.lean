module

public import LeanPractice.PathOverlap.Internal.RareDisorderPaths

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology
set_option linter.unusedVariables false
namespace LeanPractice.PathOverlap.Internal
public section
universe u

public theorem large_disorder_path_fraction_tendsto_zero : (
∀ (d : ℕ) (hd : 0 < d)
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν),
  letI : NeZero d := ⟨hd.ne'⟩
  let ρ (N : ℕ+) (z : Ω) (K : ℝ) : ℝ :=
    (Finset.univ : Finset (WalkSteps d N.val)).sup' Finset.univ_nonempty
      (fun s =>
        (∑ k : ↥(Finset.Icc (1 : ℕ) N.val),
          if K < ω ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
                (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
              walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2) z
          then (1 : ℝ) else 0) / (N.val : ℝ))
  Tendsto
    (fun K : ℝ => sSup (Set.range (fun N : ℕ+ => ∫ z, ρ N z K ∂P)))
    atTop (𝓝 0)
) := by
  intro d hd ν hν Ω mΩ P hP ω hIndep hLaw
  exact sup_integral_largeDisorderPathFraction_tendsto_zero hd ν P ω hIndep hLaw

end
end LeanPractice.PathOverlap.Internal
