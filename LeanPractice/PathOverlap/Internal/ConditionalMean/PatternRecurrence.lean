module

public import DirectedPolymer.Renewal.RenewalMassFunction
import DirectedPolymer.Frozen.RenewalEquations.Self
import DirectedPolymer.Frozen.RenewalEquations.LastGap
import Mathlib.Algebra.BigOperators.Fin
import Lean.Elab.Tactic.Omega

/-! Homogeneous positive-gap renewal mass in the existing fixed library.
The coefficient q n denotes the physical gap n+1. No positivity or summability
is needed for these finite algebraic identities. No new u definition is made. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

theorem homogeneous_mass_zero (q : ℕ → ℝ) :
    DirectedPolymer.renewalMassFunction (fun _ g => q (g.val - 1)) 0 0 (Nat.zero_le 0) = 1 :=
  DirectedPolymer.renewalMassFunction_self _ 0

theorem homogeneous_mass_last_gap (q : ℕ → ℝ) (n : ℕ) :
    DirectedPolymer.renewalMassFunction (fun _ g => q (g.val - 1))
      0 (n + 1) (Nat.zero_le _) =
    ∑ j ∈ Finset.range (n + 1),
      DirectedPolymer.renewalMassFunction (fun _ g => q (g.val - 1))
        0 j (Nat.zero_le _) * q (n - j) := by
  rw [DirectedPolymer.renewalMassFunction_eq_sum_last_gap _ 0 (n + 1) _ (by omega),
    Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have hj := j.isLt
  have hgap : (n + 1 - j.val) - 1 = n - j.val := by omega
  simp only [Nat.zero_add]
  change DirectedPolymer.renewalMassFunction _ 0 j.val _ * q ((n + 1 - j.val) - 1) = _
  rw [hgap]

theorem homogeneous_mass_recurrence (q : ℕ → ℝ) (n : ℕ) :
    DirectedPolymer.renewalMassFunction (fun _ g => q (g.val - 1))
      0 (n + 1) (Nat.zero_le _) =
    ∑ j ∈ Finset.range (n + 1), q j *
      DirectedPolymer.renewalMassFunction (fun _ g => q (g.val - 1))
        0 (n - j) (Nat.zero_le _) := by
  let u : ℕ → ℝ := fun t => DirectedPolymer.renewalMassFunction
    (fun _ g => q (g.val - 1)) 0 t (Nat.zero_le t)
  have hlast : u (n + 1) = ∑ j ∈ Finset.range (n + 1), u j * q (n - j) :=
    homogeneous_mass_last_gap q n
  change u (n + 1) = ∑ j ∈ Finset.range (n + 1), q j * u (n - j)
  rw [hlast, ← Finset.sum_range_reflect (fun j => u j * q (n - j)) (n + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hjn, mul_comm]

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
