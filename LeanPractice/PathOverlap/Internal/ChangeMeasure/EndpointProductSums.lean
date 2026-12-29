module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointProductFactors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Summing over one endpoint coordinate

The candidate pair set is arbitrary and may correlate its entrance and exit.
Only factors independent of that pair are moved outside its finite sum.
-/

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

public section

/-- Sum over the terminal pair, retaining its incoming kernel and internal mass. -/
theorem sum_endpoint_product_update_last {n : ℕ} (K u : ℕ → ℝ)
    (x : Fin (n + 1) → ℕ × ℕ) (C : Finset (ℕ × ℕ)) :
    let f (y : Fin (n + 1) → ℕ × ℕ) (j : Fin (n + 1)) : ℝ :=
      K ((y j).1 - (if j.val = 0 then 0 else (y ⟨j.val - 1, by omega⟩).2)) *
        u ((y j).2 - (y j).1)
    let W (y : Fin (n + 1) → ℕ × ℕ) : ℝ := ∏ j, f y j
    let p := if n = 0 then 0 else (x ⟨n - 1, by omega⟩).2
    (∑ v ∈ C, W (Function.update x (Fin.last n) v)) =
      (∏ j ∈ Finset.univ.erase (Fin.last n), f x j) *
        ∑ v ∈ C, K (v.1 - p) * u (v.2 - v.1) := by
  intro f W p
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rcases v with ⟨a, b⟩
  exact (endpoint_product_update_last K u x a b).trans (mul_assoc _ _ _)

/-- Sum over an interior pair with both adjacent kernels retained inside the sum
and the successor's unchanged internal mass outside it. -/
theorem sum_endpoint_product_update_interior {n : ℕ} (K u : ℕ → ℝ)
    (x : Fin (n + 1) → ℕ × ℕ) (i : Fin n) (C : Finset (ℕ × ℕ)) :
    let f (y : Fin (n + 1) → ℕ × ℕ) (j : Fin (n + 1)) : ℝ :=
      K ((y j).1 - (if j.val = 0 then 0 else (y ⟨j.val - 1, by omega⟩).2)) *
        u ((y j).2 - (y j).1)
    let W (y : Fin (n + 1) → ℕ × ℕ) : ℝ := ∏ j, f y j
    let p := if i.val = 0 then 0 else (x ⟨i.val - 1, by omega⟩).2
    let q := (x i.succ).1
    (∑ v ∈ C, W (Function.update x i.castSucc v)) =
      (u ((x i.succ).2 - (x i.succ).1) *
        ∏ j ∈ (Finset.univ.erase i.castSucc).erase i.succ, f x j) *
          ∑ v ∈ C, K (v.1 - p) * u (v.2 - v.1) * K (q - v.2) := by
  intro f W p q
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rcases v with ⟨a, b⟩
  exact (endpoint_product_update_interior K u x i a b).trans
    (by dsimp only [f, p, q]; ring)

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
