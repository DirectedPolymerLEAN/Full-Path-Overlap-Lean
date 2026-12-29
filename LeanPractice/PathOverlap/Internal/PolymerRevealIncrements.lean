module

public import LeanPractice.PathOverlap.Internal.PolymerRevealProcess
import Mathlib.Tactic

/-! Flattening row reveals preserves their actual increments at row boundaries. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace LeanPractice.PathOverlap.Internal
public section
variable {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)

theorem polymerRevealTotal_succ_eq_row
    (ω : ℕ+ × LatticeSite d → ℝ) (N r : ℕ)
    (hr : r < N * (latticeBox d (N + 1)).card) :
    polymerRevealTotal hd ν β hExp ω N (r + 1) =
      kernelMass (polymerRevealRow hd ν β hExp ω (latticeBox d (N + 1))
        (revealRow ⟨(latticeBox d (N + 1)).card,
          Finset.card_pos.mpr (latticeBox_nonempty d (N + 1))⟩ r)
        (r % (latticeBox d (N + 1)).card + 1)) := by
  let s := latticeBox d (N + 1)
  let hs := latticeBox_nonempty d (N + 1)
  let m : ℕ+ := ⟨s.card, Finset.card_pos.mpr hs⟩
  let n := revealRow m r
  let i := r % s.card
  have hr1 : r + 1 ≤ N * s.card := Nat.succ_le_of_lt hr
  have hn : n.val ≤ N + 1 :=
    (revealRow_le_of_lt m r N hr).trans (Nat.le_succ N)
  change kernelMass (polymerRevealRow hd ν β hExp ω s
    (revealRow m (min (r + 1) (N * s.card)))
    ((min (r + 1) (N * s.card)) % s.card)) =
      kernelMass (polymerRevealRow hd ν β hExp ω s n (i + 1))
  rw [Nat.min_eq_left hr1]
  by_cases hlast : i + 1 = s.card
  · have hlast' : r % m.val + 1 = m.val := hlast
    have hmod : (r + 1) % s.card = 0 := by
      change (r + 1) % m.val = 0
      rw [reveal_mod_succ, ite_eq_left hlast']
    have hprev : (revealRow m (r + 1)).val - 1 = n.val := by
      change ((r + 1) / m.val + 1) - 1 = r / m.val + 1
      rw [Nat.add_sub_cancel, reveal_div_succ, ite_eq_left hlast']
    rw [hmod, kernelMass_polymerRevealRow_zero, hlast,
      polymerRevealRow_full_box hd ν β hExp ω n (N + 1) hn,
      kernelMass_endpointPartitionKernel]
    rw [hprev]
  · have hlast' : r % m.val + 1 ≠ m.val := hlast
    have hmod : (r + 1) % s.card = i + 1 := by
      change (r + 1) % m.val = r % m.val + 1
      rw [reveal_mod_succ, ite_eq_right hlast']
    have hrow : revealRow m (r + 1) = n := by
      apply Subtype.ext
      change (r + 1) / m.val + 1 = r / m.val + 1
      rw [reveal_div_succ, ite_eq_right hlast', Nat.add_zero]
    rw [hmod, hrow]

theorem polymerRevealTotal_step
    (ω : ℕ+ × LatticeSite d → ℝ) (N r : ℕ)
    (hr : r < N * (latticeBox d (N + 1)).card) :
    let s := latticeBox d (N + 1)
    let hs := latticeBox_nonempty d (N + 1)
    let n := revealRow ⟨s.card, Finset.card_pos.mpr hs⟩ r
    let x := cyclicSite s hs (r % s.card)
    polymerRevealTotal hd ν β hExp ω N (r + 1) -
      polymerRevealTotal hd ν β hExp ω N r =
        (polymerRowAverage hd ν β hExp ω n).coeff x *
          (normalizedDisorderWeight ν β hExp (ω (n, x)) - 1) := by
  let s := latticeBox d (N + 1)
  let hs := latticeBox_nonempty d (N + 1)
  let m : ℕ+ := ⟨s.card, Finset.card_pos.mpr hs⟩
  let n := revealRow m r
  let i := r % s.card
  rw [polymerRevealTotal_succ_eq_row hd ν β hExp ω N r hr]
  change kernelMass (polymerRevealRow hd ν β hExp ω s n (i + 1)) -
    kernelMass (polymerRevealRow hd ν β hExp ω s (revealRow m (min r (N * s.card)))
      ((min r (N * s.card)) % s.card)) = _
  rw [Nat.min_eq_left hr.le, polymerRevealRow_step hd ν β hExp ω s hs n i
    (Nat.mod_lt r (Finset.card_pos.mpr hs)), map_add, kernelMass_single]
  ring

end
end LeanPractice.PathOverlap.Internal
