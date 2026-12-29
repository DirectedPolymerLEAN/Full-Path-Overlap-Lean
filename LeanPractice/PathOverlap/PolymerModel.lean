module

public import LeanPractice.PathOverlap.WeightedSumLogDefect

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical

namespace LeanPractice.PathOverlap

@[expose] public section

abbrev LatticeSite (d : ℕ) := Fin d → ℤ

abbrev WalkSteps (d N : ℕ) := Fin N → Fin d × Bool

abbrev AdmissibleTemperature (ν : Measure ℝ) [IsProbabilityMeasure ν] :=
  {β : ℝ // 0 < β ∧ β ∈ integrableExpSet id ν}

def walkPosition {d N : ℕ} (s : WalkSteps d N) (k : Fin N) : LatticeSite d :=
  fun i => ∑ j : Fin N,
    if j ≤ k ∧ (s j).1 = i then (if (s j).2 then (1 : ℤ) else -1) else 0

noncomputable def pathWeight {d N : ℕ} (_hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : ℕ × LatticeSite d → ℝ) (s : WalkSteps d N) : ℝ :=
  ∏ k : Fin N, Real.exp (β.val * η (k.val, walkPosition s k) - cgf id ν β.val)

noncomputable def normalizedPartition {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : ℕ × LatticeSite d → ℝ) (N : ℕ) : ℝ :=
  (∑ s : WalkSteps d N, pathWeight hd ν β η s) / (2 * (d : ℝ)) ^ N

noncomputable def polymerMarginal {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : ℕ × LatticeSite d → ℝ) (k : Fin N) (x : LatticeSite d) : ℝ :=
  (∑ s : WalkSteps d N,
    if walkPosition s k = x then pathWeight hd ν β η s else 0) /
    (∑ s : WalkSteps d N, pathWeight hd ν β η s)

noncomputable def fullPathOverlap {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : ℕ × LatticeSite d → ℝ) (N : ℕ) (_hN : 0 < N) : ℝ :=
  (∑ k : Fin N,
    ∑ x ∈ Finset.univ.image (fun s : WalkSteps d N => walkPosition s k),
      (polymerMarginal hd ν β η k x) ^ 2) / (N : ℝ)

universe u

noncomputable def finiteFreeEnergy {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ × LatticeSite d) → Ω → ℝ)
    (_hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (N : ℕ) (β : AdmissibleTemperature ν) : ℝ :=
  if N = 0 then 0 else
    (∫ z, Real.log (normalizedPartition hd ν β (fun j => ω j z) N) ∂P) / (N : ℝ)

end
end LeanPractice.PathOverlap
