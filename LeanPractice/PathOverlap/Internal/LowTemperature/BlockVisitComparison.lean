module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseVisitedBlockSites
public import LeanPractice.PathOverlap.Frozen.LowTemperature.FiniteEnvironmentTiltDensity
public import DirectedPolymer.RandomEnvironment.SpineSites
public import DirectedPolymer.RandomEnvironment.FiniteEnvironmentTiltDensity
import Lean.Elab.Tactic.Omega

/-! Compare the actual arrivals in a translated block with those selected by
the fixed-path tilt. Both filters include the final arrival and omit time zero. -/

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace LeanPractice.PathOverlap.Internal
public section

/-- Restrict the full path to the block before collecting the local visits.
The path may leave and return to the spatial box. -/
theorem filter_spineSites_eq_coarseVisitedBlockSites {d : ℕ+} (n k : ℕ+) (N : ℕ)
    (hN : k.val * n.val ≤ N) (a : LatticeSite d) (r : ℕ) (x : LatticeSite d)
    (steps : DirectedPolymer.PathIncrements d (N - 0)) :
    let S := fun i : ↥(Finset.Icc (1 : ℕ+) n) =>
      DirectedPolymer.pathPosition 0 N x steps
        ⟨(k.val - 1) * n.val + i.val.val, Nat.zero_le _, by
          refine (Nat.add_le_add_left (show i.val.val ≤ n.val from
            (Finset.mem_Icc.mp i.property).2) _).trans ?_
          rw [← Nat.succ_mul, Nat.succ_eq_add_one,
            Nat.sub_add_cancel (show 1 ≤ k.val from k.property)]
          exact hN⟩
    Finset.univ.filter (fun p : ↥(coarseSpaceTimeBlock n k a r) =>
      p.val ∈ DirectedPolymer.spineSites 0 N (Nat.zero_le _) x steps) =
        coarseVisitedBlockSites n k a r S := by
  intro S
  let m := (k.val - 1) * n.val
  have hlast : m + n.val = k.val * n.val := by
    unfold m
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ k.val from k.property)]
  ext p
  rw [coarseVisitedBlockSites, Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  have ht := Finset.mem_Icc.mp (Finset.mem_product.mp p.property).1
  have hlo : m + 1 ≤ p.val.1.val := ht.1
  have hhi : p.val.1.val ≤ m + n.val :=
    (show p.val.1.val ≤ k.val * n.val from ht.2).trans_eq hlast.symm
  rw [DirectedPolymer.spineSites, Finset.mem_image]
  constructor
  · rintro ⟨j, _, hj⟩
    let i : ℕ+ := ⟨p.val.1.val - m, by omega⟩
    have hi : i ∈ Finset.Icc (1 : ℕ+) n := by
      apply Finset.mem_Icc.mpr
      change 1 ≤ p.val.1.val - m ∧ p.val.1.val - m ≤ n.val
      omega
    have he : p.val.1.val = m + i.val :=
      (Nat.add_sub_of_le (by omega : m ≤ p.val.1.val)).symm
    have htj : 0 + j.val + 1 = p.val.1.val := congrArg (fun t => t.1.val) hj
    exact ⟨⟨i, hi⟩, he, (congrArg Prod.snd hj).symm.trans
      (congrArg (DirectedPolymer.pathPosition 0 N x steps) (Subtype.ext (htj.trans he)))⟩
  · rintro ⟨i, he, hpos⟩
    have hp : p.val.1.val ≤ N := hhi.trans (hlast.le.trans hN)
    have htpos := p.val.1.property
    let j : Fin (N - 0) := ⟨p.val.1.val - 1, by omega⟩
    have hj : 0 + j.val + 1 = p.val.1.val := by
      dsimp only [j]
      omega
    exact ⟨j, Finset.mem_univ _, Prod.ext (Subtype.ext hj)
      ((congrArg (DirectedPolymer.pathPosition 0 N x steps)
        (Subtype.ext (hj.trans he))).trans hpos.symm)⟩

/-- Constant law and tilt give the same normalized product on precisely these sites. -/
theorem finiteEnvironmentTiltDensity_filter_spineSites {d : ℕ+} (n k : ℕ+) (N : ℕ)
    (hN : k.val * n.val ≤ N) (a : LatticeSite d) (r : ℕ) (x : LatticeSite d)
    (steps : DirectedPolymer.PathIncrements d (N - 0))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun t : ℝ => Real.exp (β * t)) ν)
    (η : ↥(coarseSpaceTimeBlock n k a r) → ℝ) :
    let S := fun i : ↥(Finset.Icc (1 : ℕ+) n) =>
      DirectedPolymer.pathPosition 0 N x steps
        ⟨(k.val - 1) * n.val + i.val.val, Nat.zero_le _, by
          refine (Nat.add_le_add_left (show i.val.val ≤ n.val from
            (Finset.mem_Icc.mp i.property).2) _).trans ?_
          rw [← Nat.succ_mul, Nat.succ_eq_add_one,
            Nat.sub_add_cancel (show 1 ≤ k.val from k.property)]
          exact hN⟩
    DirectedPolymer.finiteEnvironmentTiltDensity
      (fun _ : ↥(coarseSpaceTimeBlock n k a r) => ν)
      (Finset.univ.filter (fun p : ↥(coarseSpaceTimeBlock n k a r) =>
        p.val ∈ DirectedPolymer.spineSites 0 N (Nat.zero_le _) x steps))
      (fun _ => β) (fun _ _ => hExp) η =
      finiteEnvironmentTiltDensity ν β hExp (coarseVisitedBlockSites n k a r S) η := by
  intro S
  unfold DirectedPolymer.finiteEnvironmentTiltDensity finiteEnvironmentTiltDensity
  rw [filter_spineSites_eq_coarseVisitedBlockSites n k N hN a r x steps]

end
end LeanPractice.PathOverlap.Internal
