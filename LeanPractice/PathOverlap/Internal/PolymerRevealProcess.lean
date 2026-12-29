module

public import LeanPractice.PathOverlap.Internal.PolymerRevealMeasurability
import Mathlib.Tactic

/-! The actual finite partial-total process, stopped after the prescribed horizon. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace LeanPractice.PathOverlap.Internal
public section
variable {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)

@[expose] noncomputable def polymerRevealTotal
    (ω : ℕ+ × LatticeSite d → ℝ) (N r : ℕ) : ℝ :=
  let s := latticeBox d (N + 1)
  let t := min r (N * s.card)
  kernelMass (polymerRevealRow hd ν β hExp ω s
    (revealRow ⟨s.card, Finset.card_pos.mpr (latticeBox_nonempty d (N + 1))⟩ t)
    (t % s.card))

theorem kernelMass_polymerRevealRow_zero
    (ω : ℕ+ × LatticeSite d → ℝ) (s : Finset (LatticeSite d)) (n : ℕ+) :
    kernelMass (polymerRevealRow hd ν β hExp ω s n 0) =
      normalizedPartitionFunction hd ν β hExp ω (n.val - 1) := by
  rw [polymerRevealRow_zero]
  exact kernelMass_averagedEndpointPartitionKernel hd ν β hExp ω (n.val - 1)

theorem polymerRevealTotal_at_boundary
    (ω : ℕ+ × LatticeSite d → ℝ) (N k : ℕ) (hk : k ≤ N) :
    polymerRevealTotal hd ν β hExp ω N (k * (latticeBox d (N + 1)).card) =
      normalizedPartitionFunction hd ν β hExp ω k := by
  let s := latticeBox d (N + 1)
  let m : ℕ+ := ⟨s.card, Finset.card_pos.mpr (latticeBox_nonempty d (N + 1))⟩
  change kernelMass (polymerRevealRow hd ν β hExp ω s
    (revealRow m (min (k * s.card) (N * s.card)))
    ((min (k * s.card) (N * s.card)) % s.card)) = _
  rw [Nat.min_eq_left (Nat.mul_le_mul_right s.card hk), Nat.mul_mod_left,
    kernelMass_polymerRevealRow_zero]
  have hn : (revealRow m (k * s.card)).val - 1 = k := by
    change (revealRow m (k * m.val)).val - 1 = k
    rw [revealRow_boundary m k, Nat.add_sub_cancel]
  rw [hn]

theorem polymerRevealTotal_of_le
    (ω : ℕ+ × LatticeSite d → ℝ) (N r : ℕ)
    (hr : N * (latticeBox d (N + 1)).card ≤ r) :
    polymerRevealTotal hd ν β hExp ω N r = normalizedPartitionFunction hd ν β hExp ω N := by
  have heq : polymerRevealTotal hd ν β hExp ω N r =
      polymerRevealTotal hd ν β hExp ω N (N * (latticeBox d (N + 1)).card) := by
    simp only [polymerRevealTotal, Nat.min_eq_right hr, min_self]
  exact heq.trans (polymerRevealTotal_at_boundary hd ν β hExp ω N N le_rfl)

theorem polymerRevealTotal_zero (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    polymerRevealTotal hd ν β hExp ω N 0 = 1 := by
  let s := latticeBox d (N + 1)
  let m : ℕ+ := ⟨s.card, Finset.card_pos.mpr (latticeBox_nonempty d (N + 1))⟩
  change kernelMass (polymerRevealRow hd ν β hExp ω s (revealRow m (min 0 (N * s.card)))
    ((min 0 (N * s.card)) % s.card)) = 1
  rw [Nat.zero_min, Nat.zero_mod, revealRow_zero, polymerRevealRow_zero]
  change kernelMass (simpleWalkKernel hd * endpointPartitionKernel hd ν β hExp ω 0) = 1
  rw [endpointPartitionKernel_zero, mul_one, simpleWalkKernel_mass]

theorem polymerRevealTotal_nonneg (ω : ℕ+ × LatticeSite d → ℝ) (N r : ℕ) :
    0 ≤ polymerRevealTotal hd ν β hExp ω N r := by
  unfold polymerRevealTotal
  exact kernelMass_nonneg _ (polymerRevealRow_nonneg hd ν β hExp ω _ _ _)

theorem polymerRevealTotal_le_planeMax (ω : ℕ+ × LatticeSite d → ℝ) (N r : ℕ) :
    polymerRevealTotal hd ν β hExp ω N r ≤
      2 * normalizedPartitionFunctionMax hd ν β hExp ω N := by
  let s := latticeBox d (N + 1)
  let m : ℕ+ := ⟨s.card, Finset.card_pos.mpr (latticeBox_nonempty d (N + 1))⟩
  by_cases hr : r < N * s.card
  · change kernelMass (polymerRevealRow hd ν β hExp ω s (revealRow m (min r (N * s.card)))
      ((min r (N * s.card)) % s.card)) ≤ _
    rw [Nat.min_eq_left hr.le]
    exact polymerRevealRow_mass_le_planeMax hd ν β hExp ω s (revealRow m r)
      (r % s.card) N (revealRow_le_of_lt m r N hr)
  · rw [polymerRevealTotal_of_le hd ν β hExp ω N r (Nat.le_of_not_gt hr)]
    have h := (normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω N).1.1 N le_rfl
    have hM := normalizedPartitionFunctionMax_nonneg hd ν β hExp ω N
    linarith only [h, hM]

theorem measurable_polymerRevealTotal {Ω : Type*} [MeasurableSpace Ω]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j)) (N r : ℕ) :
    @Measurable Ω ℝ
      (revealFiltration ω hMeas (latticeBox d (N + 1)) (latticeBox_nonempty d (N + 1)) N r)
      inferInstance (fun z => polymerRevealTotal hd ν β hExp (fun j => ω j z) N r) := by
  let s := latticeBox d (N + 1)
  let hs := latticeBox_nonempty d (N + 1)
  let t := min r (N * s.card)
  let m : ℕ+ := ⟨s.card, Finset.card_pos.mpr hs⟩
  let n := revealRow m t
  let : MeasurableSpace Ω := coordinateSigma ω (revealObserved s hs t)
  have hq : t / s.card ≤ N := by
    have h := Nat.div_le_div_right (c := s.card) (Nat.min_le_right r (N * s.card))
    rwa [Nat.mul_div_left N (Finset.card_pos.mpr hs)] at h
  have hn : n.val ≤ N + 1 := Nat.add_le_add_right hq 1
  apply measurable_kernelMass_of_support
    (fun z => polymerRevealRow hd ν β hExp (fun j => ω j z) s n (t % s.card)) s
  · intro z
    exact kernelReveal_support _ _ _ _
      (polymerRowAverage_support_box hd ν β hExp (fun j => ω j z) n (N + 1) hn)
      (endpointPartitionKernel_support_box hd ν β hExp (fun j => ω j z) n.val (N + 1) hn)
  · exact measurable_polymerRevealRow_before_reveal hd ν β hExp ω s hs t

theorem integrable_polymerRevealTotal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j))
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N r : ℕ) :
    Integrable (fun z => polymerRevealTotal hd ν β hExp (fun j => ω j z) N r) P := by
  have hm := measurable_polymerRevealTotal hd ν β hExp ω hMeas N r
  have hg := (integrable_normalizedPartitionFunctionMax hd ν β hExp P ω hi hLaw N).const_mul 2
  apply hg.mono'
    ((hm.mono (Filtration.le _ r) le_rfl).stronglyMeasurable.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (polymerRevealTotal_nonneg hd ν β hExp (fun j => ω j z) N r)]
    exact polymerRevealTotal_le_planeMax hd ν β hExp (fun j => ω j z) N r

end
end LeanPractice.PathOverlap.Internal
