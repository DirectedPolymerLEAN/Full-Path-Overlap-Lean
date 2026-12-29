module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseVisitedBlockSites
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarsePairCoefficient
public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt
public import LeanPractice.PathOverlap.Frozen.LowTemperature.FiniteEnvironmentTiltDensity
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseBlockPenalty
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

import Drafts.PathOverlap.Frozen.CoarseVisitedPairSum
import Drafts.PathOverlap.Frozen.CoarseVisitedPairSumProbability
import Drafts.PathOverlap.Frozen.TiltedBlockQuadraticMoments
import Drafts.PathOverlap.Frozen.TiltedBlockPenaltyExpectation
import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Averaging the one-block penalty over the two-dimensional walk.
See Lacoin, arXiv:0901.0699v3, (4.47)–(4.64). The finite averaging argument
adapts the project's checked FiniteAverage calculation of 13 December 2026.
-/

open scoped BigOperators Classical
open MeasureTheory ProbabilityTheory
universe u
namespace LeanPractice.PathOverlap.Internal
public section

/-- Sum the pointwise estimate f + 1_G ≤ 1 + c. The exceptional
contribution is at most the missing fraction of good walks. -/
private theorem finite_walk_average (n : ℕ) (G : WalkSteps 2 n → Prop) [DecidablePred G]
    (f : WalkSteps 2 n → ℝ) (δ c : ℝ) (hc : 0 ≤ c)
    (hG : 1 - δ ≤ (∑ s, if G s then (1 : ℝ) else 0) / (2 * (2 : ℝ)) ^ n)
    (hf : ∀ s, f s ≤ 1) (hg : ∀ s, G s → f s ≤ c) :
    (∑ s, f s) / (4 : ℝ) ^ n ≤ δ + c := by
  have den : 0 < (4 : ℝ) ^ n := by positivity
  have hcount : (Fintype.card (WalkSteps 2 n) : ℝ) = (4 : ℝ) ^ n := by
    simp
  have hsum : (∑ s, f s) + (∑ s, if G s then (1 : ℝ) else 0) ≤
      (4 : ℝ) ^ n * (1 + c) := by
    rw [← Finset.sum_add_distrib, ← hcount, ← Finset.card_univ, ← nsmul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hs : G s
    · rw [ite_eq_left hs, add_comm]
      exact add_le_add_right (hg s hs) _
    · rw [ite_eq_right hs, add_zero]
      exact (hf s).trans (le_add_of_nonneg_right hc)
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at hG
  have hsum' := (div_le_iff₀ den).mpr (hsum.trans_eq (mul_comm _ _))
  rw [add_div] at hsum'
  linarith only [hG, hsum']

theorem exists_near_zero_coarse_block_penalty_walk_average : (
∀ (δ : ℝ) (_hδ : 0 < δ),
  ∃ A : ℝ, ∃ hA : 1 ≤ A, ∃ B : ℝ, ∃ hB : 1 ≤ B,
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
        (_hmean : (∫ x : ℝ, x ∂ν) = 0) (_hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ => Real.exp (b * |x|)) ν),
      ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, 0 < β → β < ε →
        ∃ hExp : Integrable (fun x : ℝ => Real.exp (β * x)) ν,
        ∀ (K : ℝ) (_hK : 0 ≤ K) (C₆ C₇ : ℝ) (h₆ : A ≤ C₆) (h₇ : B ≤ C₇)
            (n k : ℕ+) (hn : 1 < n.val) (a x : LatticeSite 2)
            (_hx : ∀ j : Fin 2, |(x j : ℝ) - (a j : ℝ)| ≤ Real.sqrt (n.val : ℝ)),
          let r := ⌊C₆ * Real.sqrt (n.val : ℝ)⌋₊
          let D := coarseSpaceTimeBlock n k a r
          let V := fun p q : ↥D => coarsePairCoefficient n hn C₆ C₇
            (zero_lt_one.trans_le (hA.trans h₆)) (zero_lt_one.trans_le (hB.trans h₇)) p.val q.val
          let S := fun (s : WalkSteps 2 n.val) (i : ↥(Finset.Icc (1 : ℕ+) n)) =>
            x + walkPositionAt (by decide) s i.val.val (Finset.mem_Icc.mp i.property).2
          let T := fun s => coarseVisitedBlockSites n k a r (S s)
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
              (X : ↥D → Ω → ℝ) (_hi : iIndepFun X P)
              (_hLaw : ∀ p, IdentDistrib (X p) id P ν),
            let Q := fun s => P.withDensity (fun z => ENNReal.ofReal
              (finiteEnvironmentTiltDensity ν β hExp (T s) (fun p => X p z)))
            let U := fun z => ∑ p : ↥D, ∑ q : ↥D, V p q * X p z * X q z
            let weight := fun z => Real.exp (coarseBlockPenalty K (U z))
            (∀ s, IsProbabilityMeasure (Q s) ∧ Integrable weight (Q s) ∧
              (∫ z, weight z ∂(Q s)) ≤ 1) ∧
            (2 * Real.exp (K ^ 2) ≤ β ^ 2 * Real.sqrt (Real.log (n.val : ℝ)) / (800 * C₆ * C₇) →
              (∑ s : WalkSteps 2 n.val, ∫ z, weight z ∂(Q s)) / (4 : ℝ) ^ n.val ≤
                δ + Real.exp (-K) + 10 * Real.exp (-2 * K ^ 2))
) := by
  intro δ hδ
  obtain ⟨A, hA, B, hB, hwalk⟩ :=
    LeanPractice.PathOverlap.coarse_visited_pair_sum_probability δ hδ
  refine ⟨A, hA, B, hB, ?_⟩
  intro ν _ hmean hsecond hexp
  obtain ⟨ε, hε, hmom⟩ :=
    LeanPractice.PathOverlap.exists_near_zero_coarse_block_quadratic_tilted_moments.{u}
      ν hmean hsecond hexp
  refine ⟨ε, hε, ?_⟩
  intro β hβ hsmall
  obtain ⟨hExp, hm⟩ := hmom β hβ.le hsmall
  refine ⟨hExp, ?_⟩
  intro K hK C₆ C₇ h₆ h₇ n k hn a x hx r D V S T Ω _ P _ X hi hLaw Q U weight
  have hr : (r : ℝ) ≤ C₆ * Real.sqrt (n.val : ℝ) :=
    Nat.floor_le (mul_nonneg (zero_le_one.trans (hA.trans h₆)) (Real.sqrt_nonneg _))
  -- Even when the walk leaves the box, its visits have distinct block times.
  have per (s : WalkSteps 2 n.val) :
      IsProbabilityMeasure (Q s) ∧ Integrable weight (Q s) ∧
      (∫ z, weight z ∂(Q s)) ≤ 1 ∧
      (2 * Real.exp (K ^ 2) ≤ β ^ 2 / 4 * (∑ p ∈ T s, ∑ q ∈ T s, V p q) →
        (∫ z, weight z ∂(Q s)) ≤ Real.exp (-K) + 10 * Real.exp (-2 * K ^ 2)) := by
    have ht := (LeanPractice.PathOverlap.coarse_visited_pair_sum 2 n k a r (S s)).1
    obtain ⟨hprob, hlp, _, _, hlow, hvar, h10⟩ :=
      hm.2 n k hn a r C₆ C₇ (hA.trans h₆) (hB.trans h₇) hr Ω P X hi hLaw (T s) ht
    let : IsProbabilityMeasure (Q s) := hprob
    obtain ⟨hint, hle, hsharp⟩ :=
      LeanPractice.PathOverlap.coarseBlockPenalty_tilted_expectation
        Ω (Q s) U hlp (hvar.trans h10) K hK
    exact ⟨hprob, hint, hle, fun hg => (hsharp (hg.trans hlow)).2⟩
  refine ⟨fun s => ⟨(per s).1, (per s).2.1, (per s).2.2.1⟩, ?_⟩
  intro hscale
  let G := fun (s : WalkSteps 2 n.val) =>
    (∀ i : ↥(Finset.Icc (1 : ℕ+) n), ∀ j : Fin 2, |S s i j - a j| ≤ (r : ℤ)) ∧
      Real.sqrt (Real.log (n.val : ℝ)) / (200 * C₆ * C₇) < ∑ p ∈ T s, ∑ q ∈ T s, V p q
  rw [add_assoc δ]
  refine finite_walk_average n.val G (fun s => ∫ z, weight z ∂(Q s)) δ _
    (by positivity) ?_ (fun s => (per s).2.2.1) ?_
  · have hg := hwalk C₆ C₇ h₆ h₇ 2 (by decide) n k hn a x hx
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at hg
    exact hg
  · intro s hs
    apply (per s).2.2.2
    refine hscale.trans ?_
    calc
      _ = β ^ 2 / 4 * (Real.sqrt (Real.log (n.val : ℝ)) / (200 * C₆ * C₇)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs.2.le (by positivity)

end
end LeanPractice.PathOverlap.Internal
