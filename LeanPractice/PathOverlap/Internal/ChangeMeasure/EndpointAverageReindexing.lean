module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Finite internal-pattern sums under a bijective change of block labels

The factors may be signed and may include a fixed incoming gap depending on
neighboring endpoint coordinates. The full outer sum and denominator are kept.
No averaging or local-estimate hypothesis enters these finite identities.
-/

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

public section

/-- Reindex a sum of complete products over the exact dependent finite
internal carriers. Every fixed incoming factor remains in its own coordinate. -/
theorem sum_products_equiv_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι)
    (S : ι → Finset (Finset ℕ)) (H : ι → Finset ℕ → ℝ) :
    (∑ B : (i : ι) → ↥(S i), ∏ i, H i (B i).val) =
      ∑ U : (j : κ) → ↥(S (e j)), ∏ j, H (e j) (U j).val := by
  calc
    _ = ∏ i, ∑ B : ↥(S i), H i B.val :=
      (Fintype.prod_sum (fun i (B : ↥(S i)) => H i B.val)).symm
    _ = ∏ j, ∑ U : ↥(S (e j)), H (e j) U.val :=
      (e.prod_comp (fun i => ∑ B : ↥(S i), H i B.val)).symm
    _ = _ := Fintype.prod_sum (fun j (U : ↥(S (e j))) => H (e j) U.val)

/-- The same exact reindexing preserves a whole-path weighted finite sum
and its complete denominator, without any sign restriction. -/
theorem weighted_average_sum_products_equiv_reindex {ι κ α : Type*}
    [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq ι] [DecidableEq κ]
    (e : κ ≃ ι) (S : ι → Finset (Finset ℕ))
    (G : α → ℝ) (H : α → ι → Finset ℕ → ℝ) (D : ℝ) :
    (∑ s : α, G s * ∑ B : (i : ι) → ↥(S i), ∏ i, H s i (B i).val) / D =
      (∑ s : α, G s * ∑ U : (j : κ) → ↥(S (e j)), ∏ j, H s (e j) (U j).val) / D := by
  apply congrArg (fun t : ℝ => t / D)
  apply Finset.sum_congr rfl
  intro s _
  exact congrArg (fun t : ℝ => G s * t) (sum_products_equiv_reindex e S (H s))

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
