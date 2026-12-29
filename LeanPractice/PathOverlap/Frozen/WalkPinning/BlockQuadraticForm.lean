module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.ChangeMatrixEntry
public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningBlockQuadraticForm {d N : ℕ}
    (hd : 0 < d) (L : ℕ+) (s : WalkSteps d N) (k : ℕ+)
    (hk : (k : ℕ) * (L : ℕ) ≤ N) : ℝ :=
  let time (i : ↥(Finset.Icc (1 : ℕ) (L : ℕ))) : Fin (N + 1) :=
    ⟨((k : ℕ) - 1) * (L : ℕ) + i.val,
      Nat.lt_succ_of_le (calc
        _ ≤ ((k : ℕ) - 1) * (L : ℕ) + (L : ℕ) :=
          Nat.add_le_add_left (Finset.mem_Icc.mp i.property).2 _
        _ = (((k : ℕ) - 1) + 1) * (L : ℕ) := by
          rw [Nat.add_mul, one_mul]
        _ = (k : ℕ) * (L : ℕ) :=
          congrArg (fun a : ℕ => a * (L : ℕ))
            (Nat.sub_add_cancel (show (1 : ℕ) ≤ (k : ℕ) from k.property))
        _ ≤ N := hk)⟩
  let increment (i : ↥(Finset.Icc (1 : ℕ) (L : ℕ))) (r : Fin d) : ℝ :=
    ((walkPositionAt hd s (time i).val (Nat.le_of_lt_succ (time i).isLt) r -
      walkPositionAt hd s ((time i).val - 1)
        ((Nat.sub_le (time i).val 1).trans (Nat.le_of_lt_succ (time i).isLt)) r : ℤ) : ℝ)
  show ℝ from -(∑ i : ↥(Finset.Icc (1 : ℕ) (L : ℕ)),
    ∑ j : ↥(Finset.Icc (1 : ℕ) (L : ℕ)),
      walkPinningChangeMatrixEntry L i j * ∑ r : Fin d, increment i r * increment j r)
end
end LeanPractice.PathOverlap
