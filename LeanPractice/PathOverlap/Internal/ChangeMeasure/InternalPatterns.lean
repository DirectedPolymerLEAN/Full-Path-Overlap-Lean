module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.PatternTranslation
public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingChains
import Mathlib.Tactic

/-! The strict-interior parameterization and the original conditional-pattern
carrier are the same finite set of marked intervals, including a=b. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.ConditionalMean
open LeanPractice.PathOverlap.Internal.RenewalComparison
open LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem sum_internal_patterns_eq_source_patterns {N : ℕ}
    (a b : Fin (N + 1)) (hab : a ≤ b) (F : Finset ℕ → ℝ) :
    (∑ B ∈ (Finset.Ioo a.val b.val).powerset,
      if a.val = b.val then F ∅ else F (insert b.val B)) =
      ∑ A : {A : Finset ↥(Finset.Icc (1 : ℕ) N) //
        (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
          max a.val (A.sup (fun k => k.val)) = b.val},
        F (A.val.map (Function.Embedding.subtype _)) := by
  rw [sum_source_patterns_eq_absolute a b hab F, sum_endpoint_patterns_eq_powerset]
  by_cases heq : a = b
  · subst b
    simp only [Finset.Ioo_self, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self a.val),
      Finset.powerset_empty, Finset.sum_singleton, ite_true, Finset.sup_empty,
      bot_eq_zero, Nat.max_zero]
  · have hne : a.val ≠ b.val := fun h => heq (Fin.ext h)
    have habN : a.val ≤ b.val := hab
    have hab' : a.val < b.val := by omega
    have hb : 0 < b.val := by omega
    simp only [ite_eq_right hne]
    symm
    calc
      _ = ∑ C ∈ (Finset.Icc (a.val + 1) b.val).powerset,
          if b.val ∈ C then F C else 0 := by
        apply Finset.sum_congr rfl
        intro C hC
        have hC' : C ⊆ Finset.Icc 1 b.val := by
          intro k hk
          have h := Finset.mem_Icc.mp ((Finset.mem_powerset.mp hC) hk)
          exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
        have ht : max a.val (C.sup id) = b.val ↔ C.sup id = b.val := by omega
        simp only [ht, sup_eq_terminal_iff_mem hb hC']
      _ = ∑ B ∈ ((Finset.Icc (a.val + 1) b.val).erase b.val).powerset,
          F (insert b.val B) :=
        sum_powerset_containing _ b.val (Finset.mem_Icc.mpr ⟨hab', le_rfl⟩) F
      _ = _ := by
        have hs : (Finset.Icc (a.val + 1) b.val).erase b.val = Finset.Ioo a.val b.val := by
          ext k
          simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ioo]
          omega
        rw [hs]

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
