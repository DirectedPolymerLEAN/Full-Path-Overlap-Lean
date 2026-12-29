-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.Revised.AnnealedFreeEnergy
public import LeanPractice.PathOverlap.Frozen.Revised.PolymerPathProbability
public import LeanPractice.PathOverlap.Frozen.Revised.PathIntervalOverlap
public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.Real

import Drafts.PathOverlap.Providers.FavoritePaths

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical NNReal
universe u
namespace LeanPractice.PathOverlap
public section
theorem exists_favorite_paths : (
∀ (d : ℕ) (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (β : ℝ≥0) (_hβ : 0 < β)
  (_hRegime : annealedFreeEnergy ν β = ⊤ ∨
    (∫ x : ℝ, x ∂ν) = 0 ∧ (∫ x : ℝ, x ^ 2 ∂ν) = 1 ∧
    (∃ t : ℝ, 0 < t ∧ Integrable (fun x : ℝ => Real.exp (t * |x|)) ν) ∧
    ∃ hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν,
      StrongDisorder hd ν β hExp P ω)
  (η ε : ℝ) (_hη : η ∈ Ioo (0 : ℝ) 1) (_hε : ε ∈ Ioo (0 : ℝ) 1),
  ∃ J N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, N₀ ≤ N →
    1 - ε ≤ P.real {z | ∃ t : Fin J → WalkSteps d N,
      1 - ε ≤ ∑ s : WalkSteps d N,
        if ∃ j : Fin J, ∀ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N),
            η * (N : ℝ) ≤ ((Finset.Icc a b).card : ℝ) →
            δ ≤ pathIntervalOverlap hd s (t j) a b ha hab hb
        then polymerPathProbability hd β (fun p => ω p z) N s else 0}
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.exists_favorite_paths
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
