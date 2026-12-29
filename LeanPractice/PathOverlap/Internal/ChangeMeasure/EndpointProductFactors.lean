module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-!
# The factors changed by replacing one endpoint pair

This is finite real algebra for the product in `cm#coordinate-iteration`.
No ordering, positive-gap or sign assumption is imposed. The first coordinate
has incoming exit zero; every later coordinate uses the preceding pair's exit.
-/

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

public section

/-- A factor outside the updated coordinate and its immediate successor is fixed. -/
theorem endpoint_factor_update_of_ne {n : ℕ} (K u : ℕ → ℝ)
    (x : Fin (n + 1) → ℕ × ℕ) (i j : Fin (n + 1)) (a b : ℕ)
    (hji : j ≠ i) (hnext : j.val ≠ i.val + 1) :
    let f (y : Fin (n + 1) → ℕ × ℕ) (k : Fin (n + 1)) : ℝ :=
      K ((y k).1 - (if k.val = 0 then 0 else (y ⟨k.val - 1, by omega⟩).2)) *
        u ((y k).2 - (y k).1)
    f (Function.update x i (a, b)) j = f x j := by
  dsimp only
  simp only [Function.update_of_ne hji]
  by_cases hz : j.val = 0
  · simp only [hz, ite_true]
  · have hp : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) ≠ i := by
      intro he
      have hv := congrArg Fin.val he
      change j.val - 1 = i.val at hv
      omega
    simp only [hz, ite_false, Function.update_of_ne hp]

/-- The last coordinate has an incoming kernel and internal mass, with no outgoing kernel. -/
theorem endpoint_product_update_last {n : ℕ} (K u : ℕ → ℝ)
    (x : Fin (n + 1) → ℕ × ℕ) (a b : ℕ) :
    let f (y : Fin (n + 1) → ℕ × ℕ) (j : Fin (n + 1)) : ℝ :=
      K ((y j).1 - (if j.val = 0 then 0 else (y ⟨j.val - 1, by omega⟩).2)) *
        u ((y j).2 - (y j).1)
    let W (y : Fin (n + 1) → ℕ × ℕ) : ℝ := ∏ j, f y j
    let p := if n = 0 then 0 else (x ⟨n - 1, by omega⟩).2
    W (Function.update x (Fin.last n) (a, b)) =
      (∏ j ∈ Finset.univ.erase (Fin.last n), f x j) * K (a - p) * u (b - a) := by
  intro f W p
  have hlast : f (Function.update x (Fin.last n) (a, b)) (Fin.last n) =
      K (a - p) * u (b - a) := by
    dsimp only [f, p, Fin.val_last]
    simp only [Function.update_self]
    by_cases hn : n = 0
    · simp only [hn, ite_true]
    · have hp : (⟨n - 1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
        intro he
        have hv := congrArg Fin.val he
        change n - 1 = n at hv
        omega
      simp only [hn, ite_false, Function.update_of_ne hp]
  have hout : (∏ j ∈ Finset.univ.erase (Fin.last n),
      f (Function.update x (Fin.last n) (a, b)) j) =
      ∏ j ∈ Finset.univ.erase (Fin.last n), f x j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    have hnext : j.val ≠ (Fin.last n).val + 1 := by have hjn := j.isLt; simp only [Fin.val_last]; omega
    exact endpoint_factor_update_of_ne K u x (Fin.last n) j a b hji hnext
  change (∏ j, f (Function.update x (Fin.last n) (a, b)) j) = _
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (Fin.last n)), hout, hlast]
  exact (mul_assoc _ _ _).symm

/-- Updating an interior coordinate changes its incoming factor and the next
incoming kernel; the next coordinate's internal mass remains outside the sum. -/
theorem endpoint_product_update_interior {n : ℕ} (K u : ℕ → ℝ)
    (x : Fin (n + 1) → ℕ × ℕ) (i : Fin n) (a b : ℕ) :
    let f (y : Fin (n + 1) → ℕ × ℕ) (j : Fin (n + 1)) : ℝ :=
      K ((y j).1 - (if j.val = 0 then 0 else (y ⟨j.val - 1, by omega⟩).2)) *
        u ((y j).2 - (y j).1)
    let W (y : Fin (n + 1) → ℕ × ℕ) : ℝ := ∏ j, f y j
    let p := if i.val = 0 then 0 else (x ⟨i.val - 1, by omega⟩).2
    let q := (x i.succ).1
    W (Function.update x i.castSucc (a, b)) =
      (u ((x i.succ).2 - (x i.succ).1) *
        ∏ j ∈ (Finset.univ.erase i.castSucc).erase i.succ, f x j) *
          K (a - p) * u (b - a) * K (q - b) := by
  intro f W p q
  have hne : i.succ ≠ i.castSucc := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_succ, Fin.val_castSucc] at hv
    omega
  have hcurrent : f (Function.update x i.castSucc (a, b)) i.castSucc =
      K (a - p) * u (b - a) := by
    dsimp only [f, p, Fin.val_castSucc]
    simp only [Function.update_self]
    by_cases hi : i.val = 0
    · simp only [hi, ite_true]
    · have hp : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ≠ i.castSucc := by
        intro he
        have hv := congrArg Fin.val he
        change i.val - 1 = i.val at hv
        omega
      simp only [hi, ite_false, Function.update_of_ne hp]
  have hsuccessor : f (Function.update x i.castSucc (a, b)) i.succ =
      K (q - b) * u ((x i.succ).2 - (x i.succ).1) := by
    have hpred : (⟨i.succ.val - 1, by omega⟩ : Fin (n + 1)) = i.castSucc := by
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel]
    have hz : i.succ.val ≠ 0 := by change i.val + 1 ≠ 0; omega
    dsimp only [f, q]
    simp only [Function.update_of_ne hne, ite_eq_right hz, hpred, Function.update_self]
  have hout : (∏ j ∈ (Finset.univ.erase i.castSucc).erase i.succ,
      f (Function.update x i.castSucc (a, b)) j) =
      ∏ j ∈ (Finset.univ.erase i.castSucc).erase i.succ, f x j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hjnext := (Finset.mem_erase.mp hj).1
    have hji := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hnext : j.val ≠ i.castSucc.val + 1 := by
      intro he
      apply hjnext
      apply Fin.ext
      exact he
    exact endpoint_factor_update_of_ne K u x i.castSucc j a b hji hnext
  change (∏ j, f (Function.update x i.castSucc (a, b)) j) = _
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i.castSucc),
    ← Finset.prod_erase_mul (Finset.univ.erase i.castSucc) _
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i.succ⟩), hout, hsuccessor, hcurrent]
  ring

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
