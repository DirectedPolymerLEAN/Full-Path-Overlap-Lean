module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.LocalCutoff
import LeanPractice.PathOverlap.WalkPinningChangeWeight
import LeanPractice.PathOverlap.WalkPinningConditionalLaws

/-! One common cutoff bounds every within-block interval. Short spans,
including a=b, use normalization; long spans use the actual local estimate. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Providers
public section

theorem conditional_tilted_change_weight_le_one {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (a b : Fin (N + 1)) (hab : a ≤ b) (L : ℕ+) (K γ : ℝ)
    (hγ : 0 < γ) (hγ1 : γ < 1) (I : Finset ℕ+)
    (hI : ∀ k ∈ I, k.val * L.val ≤ N) :
    walkPinningConditionalRenewalExpectation hd hd3 a b hab
      (fun A hA => walkPinningTiltedExpectation hd a A hA
        (fun s => walkPinningChangeWeight hd L K γ hγ hγ1 s I hI)) ≤ 1 := by
  calc
    _ ≤ walkPinningConditionalRenewalExpectation hd hd3 a b hab
        (fun _ _ => (1 : ℝ)) := by
      apply conditional_renewal_expectation_mono
      intro A hA
      calc
        _ ≤ walkPinningTiltedExpectation hd a A hA (fun _ => (1 : ℝ)) :=
          tilted_expectation_mono hd a A hA _ _
            (fun s => walkPinningChangeWeight_le_one hd L K γ hγ hγ1 s I hI)
        _ = 1 := tilted_expectation_const hd a A hA 1
    _ = 1 := conditional_renewal_expectation_const hd hd3 a b hab 1

/-- The scale and its cutoff are uniform in all physical endpoints, including
unit and zero spans. The short-span indicator has an inclusive boundary. -/
theorem conditional_first_block_all_span_bound
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ L0 : ℕ+, ∀ L : ℕ+, L0 ≤ L →
      ∃ K : ℝ, 0 < K ∧ ∀ a b : Fin (L.val + 1), ∀ hab : a ≤ b,
        1 ≤ a.val →
        walkPinningConditionalRenewalExpectation (by decide : 0 < 3) (by decide : 3 ≤ 3)
          a b hab (fun A hA => walkPinningTiltedExpectation (by decide : 0 < 3) a A hA
            (fun s => walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s {1}
              (by intro k hk; have hk1 := Finset.mem_singleton.mp hk; subst k; simp))) ≤
          δ + if ((b.val - a.val : ℕ) : ℝ) ≤ ε * (L.val : ℝ) then 1 else 0 := by
  obtain ⟨L0, hL0⟩ := conditional_first_block_cutoff_eventually_small γ hγ hγ1 ε δ hε hδ
  refine ⟨L0, ?_⟩
  intro L hL
  obtain ⟨K, hK, hlocal⟩ := hL0 L hL
  refine ⟨K, hK, ?_⟩
  intro a b hab ha
  by_cases hshort : ((b.val - a.val : ℕ) : ℝ) ≤ ε * (L.val : ℝ)
  · rw [ite_eq_left hshort]
    have hone := conditional_tilted_change_weight_le_one (by decide : 0 < 3)
      (by decide : 3 ≤ 3) a b hab L K γ hγ hγ1 {1}
      (by intro k hk; have hk1 := Finset.mem_singleton.mp hk; subst k; simp)
    exact hone.trans (by linarith only [hδ])
  · rw [ite_eq_right hshort, add_zero]
    have hspan : ε * (L.val : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) := by
      rw [← Nat.cast_sub (show a.val ≤ b.val from hab)]
      exact (lt_of_not_ge hshort).le
    exact hlocal a b hab ha hspan

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
