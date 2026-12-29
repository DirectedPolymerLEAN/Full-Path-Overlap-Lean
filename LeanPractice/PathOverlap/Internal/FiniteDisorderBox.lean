module

public import LeanPractice.PathOverlap.Internal.PartitionPerturbation
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! A polynomial-size box containing every site visited by a finite walk. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal

@[expose] public section

def latticeBox (d N : ℕ) : Finset (LatticeSite d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ))

theorem card_latticeBox (d N : ℕ) : (latticeBox d N).card = (2 * N + 1) ^ d := by
  have hc : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [latticeBox, Fintype.card_piFinset, hc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem walkPositionAt_mem_latticeBox {d N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) (k : ℕ) (hk : k ≤ N) :
    walkPositionAt hd s k hk ∈ latticeBox d N := by
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  apply abs_le.mp
  change |∑ j : Fin N, if j.val < k ∧ (s j).1 = i then
    (if (s j).2 then (1 : ℤ) else -1) else 0| ≤ (N : ℤ)
  calc
    _ ≤ ∑ j : Fin N, |if j.val < k ∧ (s j).1 = i then
        (if (s j).2 then (1 : ℤ) else -1) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs <;> norm_num
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem abs_log_partitionFunction_sub_le_box {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η ζ : ℕ+ × LatticeSite d → ℝ) :
    |Real.log (partitionFunction hd β η N) - Real.log (partitionFunction hd β ζ N)| ≤
      (β : ℝ) * ∑ k : ↥(Finset.Icc (1 : ℕ) N),
        ∑ x ∈ latticeBox d N,
          |η ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
            (Finset.mem_Icc.mp k.property).1⟩ : ℕ+), x) -
            ζ ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
              (Finset.mem_Icc.mp k.property).1⟩ : ℕ+), x)| := by
  apply abs_log_partitionFunction_sub_le hd β η ζ _
  intro s
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k : ↥(Finset.Icc (1 : ℕ) N),
        |η ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2) -
          ζ ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
            (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
            walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      let t : ℕ+ := ⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1⟩
      let x₀ := walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2
      change |η (t, x₀) - ζ (t, x₀)| ≤ ∑ x ∈ latticeBox d N, |η (t, x) - ζ (t, x)|
      exact Finset.single_le_sum (fun x _ => abs_nonneg (η (t, x) - ζ (t, x)))
        (walkPositionAt_mem_latticeBox hd s _ _)

theorem partitionFunction_congr_on_box {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η ζ : ℕ+ × LatticeSite d → ℝ)
    (h : ∀ (k : ↥(Finset.Icc (1 : ℕ) N)) (x : LatticeSite d), x ∈ latticeBox d N →
      η ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Finset.mem_Icc.mp k.property).1⟩ : ℕ+), x) =
        ζ ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+), x)) :
    partitionFunction hd β η N = partitionFunction hd β ζ N := by
  change (∑ s : WalkSteps d N, polymerPathWeight hd β η s) / (2 * (d : ℝ)) ^ N = _
  apply congrArg (fun a : ℝ => a / (2 * (d : ℝ)) ^ N)
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg (fun a : ℝ => Real.exp ((β : ℝ) * a))
  apply Finset.sum_congr rfl
  intro k _
  exact h k _ (walkPositionAt_mem_latticeBox hd s _ _)

end
end LeanPractice.PathOverlap.Internal
