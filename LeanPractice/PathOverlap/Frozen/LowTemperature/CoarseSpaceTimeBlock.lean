module

public import LeanPractice.PathOverlap.PolymerModel
public import Mathlib.Data.PNat.Interval
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Finset.Prod

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap
public section

/-- The kth block of n physical times with a closed spatial box of radius r. -/
@[expose] noncomputable def coarseSpaceTimeBlock {d : ℕ} (n k : ℕ+)
    (center : LatticeSite d) (r : ℕ) : Finset (ℕ+ × LatticeSite d) :=
  (Finset.Icc (Nat.succPNat ((k.val - 1) * n.val)) (k * n)) ×ˢ
    Finset.Icc (α := LatticeSite d) (fun j => center j - (r : ℤ)) (fun j => center j + (r : ℤ))

end
end LeanPractice.PathOverlap
