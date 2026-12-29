module

public import LeanPractice.PathOverlap.Internal.FinitePolymerOverlap
import LeanPractice.PathOverlap.Internal.FiniteProbabilityBounds
import Mathlib.Tactic.NormNum
import Drafts.PathOverlap.Frozen.AveragingConditionalOverlap

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology NNReal
set_option linter.unusedVariables false
namespace LeanPractice.PathOverlap.Internal
public section
universe u

public theorem small_expected_interval_overlap_indicator_le_conditional_overlap_mass : (
∀ (d : ℕ) (hd : 0 < d) (β : ℝ≥0) (hβ : 0 < β)
  (ω : ℕ+ × LatticeSite d → ℝ)
  (N : ℕ+) (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1)
  (δ : ℝ) (hδ : 0 < δ),
  let A : Prop :=
    ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η * (N.val : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) ∧
      expectedIntervalOverlap (N := N.val) hd β ω a b ha hab hb ≤ δ
  let B (s : WalkSteps d N.val) : Prop :=
    ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η * (N.val : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) ∧
      conditionalOverlap hd β ω a b ha hab hb s ≤ 2 * δ
  (if A then (1 : ℝ) else 0) ≤
    2 * ∑ s : WalkSteps d N.val,
      if B s then polymerPathProbability hd β ω N.val s else 0
) := by
  intro d hd β hβ ω N η hη δ hδ A B
  by_cases hA : A
  · rw [ite_eq_left hA]
    obtain ⟨a, b, ha, hab, hb, hLength, hR⟩ := hA
    let p (s : WalkSteps d N.val) := polymerPathProbability hd β ω N.val s
    let r (s : WalkSteps d N.val) := conditionalOverlap hd β ω a b ha hab hb s
    have hmean : (∑ s, p s * r s) ≤ δ :=
      (LeanPractice.PathOverlap.expectedIntervalOverlap_eq_sum_polymerPathProbability_mul_conditionalOverlap
        d hd β hβ ω N.val N.property a b ha hab hb).symm.trans_le hR
    have hmass : 1 ≤ 2 * ∑ s, if r s ≤ 2 * δ then p s else 0 :=
      one_le_two_mul_mass_le_two_mean_bound p r
        (fun s => (polymerPathProbability_pos hd β ω s).le)
        (sum_polymerPathProbability hd β ω N.val)
        (fun s => conditionalOverlap_nonneg hd β ω a b ha hab hb s) δ hδ hmean
    apply hmass.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro s _
    by_cases hs : r s ≤ 2 * δ
    · have hB : B s := ⟨a, b, ha, hab, hb, hLength, hs⟩
      simp only [hs, hB, ite_true, p]
      exact le_rfl
    · simp only [hs, ite_false]
      split_ifs
      · exact (polymerPathProbability_pos hd β ω s).le
      · rfl
  · rw [ite_eq_right hA]
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro s _
    split_ifs
    · exact (polymerPathProbability_pos hd β ω s).le
    · rfl

end
end LeanPractice.PathOverlap.Internal
