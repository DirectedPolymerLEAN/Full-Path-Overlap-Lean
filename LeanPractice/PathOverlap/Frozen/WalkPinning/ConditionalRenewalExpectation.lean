module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.PreviousMarkedTime
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionProbability
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionGreenFunction
public import Mathlib.Data.Fintype.Powerset

open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningConditionalRenewalExpectation {d N : ℕ}
    (hd : 0 < d) (_hd3 : 3 ≤ d) (a b : Fin (N + 1)) (_hab : a ≤ b)
    (F : (A : Finset ↥(Finset.Icc (1 : ℕ) N)) →
      (∀ k ∈ A, a.val < k.val) → ℝ) : ℝ :=
  let patterns := {A : Finset ↥(Finset.Icc (1 : ℕ) N) //
    (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
      max a.val (A.sup (fun k => k.val)) = b.val}
  let weight (A : patterns) : ℝ :=
    ∏ k ∈ A.val,
      walkCollisionProbability hd
          (k.val - max a.val (walkPinningPreviousMarkedTime A.val k).val) /
        (walkCollisionGreenFunction hd).toReal
  (∑ A : patterns, weight A * F A.val (fun k hk => (A.property.1 k hk).1)) /
    (∑ A : patterns, weight A)
end
end LeanPractice.PathOverlap
