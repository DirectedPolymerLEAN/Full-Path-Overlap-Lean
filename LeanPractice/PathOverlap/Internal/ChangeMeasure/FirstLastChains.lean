module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FirstLastPatterns
public import LeanPractice.PathOverlap.Internal.RenewalComparison.FiniteChains
import Mathlib.Tactic

/-! Exact removal of the first incoming factor from a local marked pattern.
The incoming factor remains in all sums. A singleton has internal weight one. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
public section

theorem finiteChainWeight_first_last (w : ℕ → ℕ → ℝ) (p a b : ℕ)
    (hpa : p ≤ a) (hab : a ≤ b) (B : Finset ℕ) (hB : B ⊆ Finset.Ioo a b) :
    finiteChainWeight w p (insert a (insert b B)) =
      w p a * if a = b then 1 else finiteChainWeight w a (insert b B) := by
  by_cases heq : a = b
  · subst b
    have hBe : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun k hk => by
      have h := Finset.mem_Ioo.mp (hB hk)
      omega)
    rw [hBe, Finset.insert_eq_of_mem (Finset.mem_insert_self a ∅),
      Finset.insert_empty, finiteChainWeight_singleton, ite_eq_left rfl, mul_one]
  · have hab' : a < b := lt_of_le_of_ne hab heq
    rw [ite_eq_right heq]
    apply finiteChainWeight_insert_min w p a (insert b B) hpa
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hab'
    · exact (Finset.mem_Ioo.mp (hB hk)).1

/-- A local constrained chain splits into its entrance, exit and strict
interior. No incoming transition is dropped during this exact expansion. -/
theorem sum_interval_chain_by_first_last (w : ℕ → ℕ → ℝ) (p l r : ℕ)
    (hpl : p ≤ l) (F : Finset ℕ → ℝ) :
    (∑ A ∈ (Finset.Icc l r).powerset.filter Finset.Nonempty,
      finiteChainWeight w p A * F A) =
      ∑ a ∈ Finset.Icc l r, ∑ b ∈ Finset.Icc a r,
        w p a * ∑ B ∈ (Finset.Ioo a b).powerset,
          (if a = b then 1 else finiteChainWeight w a (insert b B)) *
            F (insert a (insert b B)) := by
  rw [sum_nonempty_interval_patterns]
  apply Finset.sum_congr rfl
  intro a ha
  have hpa : p ≤ a := hpl.trans (Finset.mem_Icc.mp ha).1
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  rw [finiteChainWeight_first_last w p a b hpa (Finset.mem_Icc.mp hb).1 B
    (Finset.mem_powerset.mp hB)]
  ring

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
