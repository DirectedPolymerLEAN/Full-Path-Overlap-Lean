module

public import Drafts.PathOverlap.Providers.RenewalSpacingPatternBound
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal
public section

namespace RenewalGapLaw
variable (R : RenewalGapLaw)

/-- The terminal-renewal event is bounded by the same finite occupied-block pattern. -/
theorem terminal_mass_le_pattern (m : ℕ) (L : ℕ+) (I : Finset ℕ+)
    (hI : ∀ j ∈ I, j.val ≤ m) :
    (∑ A : Finset ↥(Finset.Icc (1 : ℕ) (m * L.val)),
      if A.sup (fun j => j.val) = m * L.val ∧ walkPinningVisitedBlocks L A = I then
        renewalChainWeight R.weight A else 0) ≤ R.patternEvolution L I 0 m 0 := by
  let f (J : Finset ℕ+) (_ : ℕ) : ℝ := if J = I then 1 else 0
  have hprefix : (∑ A : Finset ↥(Finset.Icc (1 : ℕ) (m * L.val)),
      if A.sup (fun j => j.val) = m * L.val ∧ walkPinningVisitedBlocks L A = I then
        renewalChainWeight R.weight A else 0) ≤ R.prefixEval (N := m * L.val) L (m * L.val) f := by
    unfold prefixEval
    apply Finset.sum_le_sum
    intro A _
    have hs : A.sup (fun j => j.val) ≤ m * L.val :=
      Finset.sup_le (fun j _ => (Finset.mem_Icc.mp j.property).2)
    rw [ite_eq_left hs]
    have hw : 0 ≤ renewalChainWeight R.weight A :=
      renewalChainWeight_nonneg R.weight (fun n hn => (R.positive n hn).le) A
    by_cases he : A.sup (fun j => j.val) = m * L.val
    · simp only [he, true_and, Nat.sub_self, R.tail_zero, mul_one]
      dsimp only [f]
      split_ifs <;> simp only [mul_one, mul_zero, le_refl]
    · rw [ite_eq_right (fun h => he h.1)]
      exact mul_nonneg (mul_nonneg hw (R.tail_pos _).le) (by dsimp only [f]; split_ifs <;> norm_num)
  have hf : I.filter (fun j => j.val ≤ 0) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro j _
    exact Nat.not_le_of_gt j.property
  rw [R.prefixEval_eq_timeEvolution L le_rfl] at hprefix
  have he := R.timeEvolution_exact_pattern L I 0 m (by simpa only [Nat.zero_add] using hI)
    ∅ (fun j hj => False.elim (Finset.notMem_empty j hj)) 0
  simp only [Nat.zero_mul, hf, ite_true] at he
  exact hprefix.trans_eq he

end RenewalGapLaw

@[expose] noncomputable def threeDimensionalRenewalLaw : RenewalGapLaw where
  weight := threeDimensionalRenewalGap
  positive := threeDimensionalRenewalGap_pos
  summable := threeDimensionalRenewalGap_summable
  mass_one := threeDimensionalRenewalGap_tail_zero

/-- Assembly of the actual walk row estimate and its exact finite event correspondence. -/
theorem three_dimensional_renewal_spacing_bound : (
∃ C2 : ℝ, 0 < C2 ∧ ∃ L0 : ℕ+,
  ∀ L : ℕ+, L0 ≤ L → ∃ C1 : ℝ, 0 < C1 ∧
    ∀ (m : ℕ+) (I : Finset ℕ+), I ⊆ Finset.Icc (1 : ℕ+) m →
      walkPinningRenewalBlockProbability (d := 3) (by decide) (by decide)
        (m.val * L.val) L I ≤
        C1 * C2 ^ I.card *
          ∏ j ∈ I,
            Real.rpow
              (((j.val - (I.filter (fun i => i < j)).sup (fun i => i.val) : ℕ) : ℝ))
              (-(7 / 5 : ℝ))
) := by
  obtain ⟨C, hC, hrow⟩ := three_dimensional_next_occupied_block_bound
  refine ⟨C, hC, 1, ?_⟩
  intro L _
  refine ⟨1, by norm_num, ?_⟩
  intro m I hI
  rw [one_mul]
  let R := threeDimensionalRenewalLaw
  have hI' : ∀ j ∈ I, j.val ≤ m.val := by
    intro j hj
    exact (Finset.mem_Icc.mp (hI hj)).2
  calc
    _ ≤ R.patternEvolution L I 0 m.val 0 := by
      change (∑ A : Finset ↥(Finset.Icc (1 : ℕ) (m.val * L.val)),
        if A.sup (fun j => j.val) = m.val * L.val ∧ walkPinningVisitedBlocks L A = I then
          renewalChainWeight R.weight A else 0) ≤ _
      exact R.terminal_mass_le_pattern m.val L I hI'
    _ ≤ RenewalGapLaw.spacingProduct C 0 I := by
      apply R.pattern_spacing_bound L C hC
        (fun a g ha hg => hrow a g L.val ha hg) I 0 m.val 0
      · intro j hj
        exact ⟨j.property, by simpa only [Nat.zero_add] using hI' j hj⟩
      · exact L.property
    _ = _ := by
      simp only [RenewalGapLaw.spacingProduct, Nat.zero_max, Real.rpow_eq_pow]

end
end LeanPractice.PathOverlap.Providers
