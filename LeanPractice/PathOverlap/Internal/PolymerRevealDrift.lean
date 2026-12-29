module

public import LeanPractice.PathOverlap.Internal.PolymerRevealRows
public import LeanPractice.PathOverlap.Internal.FinitePhaseCutoffs
import Mathlib.Tactic

/-! Realized squares and the pathwise Green drift for actual polymer rows. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
namespace LeanPractice.PathOverlap.Internal
public section

@[expose] noncomputable def polymerRowSquareSum {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (s : Finset (LatticeSite d)) (hs : s.Nonempty) (n : ℕ+) : ℝ :=
  ∑ i ∈ Finset.range s.card,
    ((polymerRowAverage hd ν β hExp ω n).coeff (cyclicSite s hs i) *
      (normalizedDisorderWeight ν β hExp (ω (n, cyclicSite s hs i)) - 1)) ^ 2

@[expose] noncomputable def polymerRowLinearError {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (s : Finset (LatticeSite d)) (hs : s.Nonempty)
    (n n₀ : ℕ+) (H : ℕ) : ℝ :=
  2 * ∑ i ∈ Finset.range s.card,
    ((polymerRowAverage hd ν β hExp ω n).coeff (cyclicSite s hs i) *
      (finiteWalkGreenKernel hd n₀.val * polymerRevealRow hd ν β hExp ω s n i).coeff (cyclicSite s hs i)) *
        centeredUpperTruncation ν (fun y => normalizedDisorderWeight ν β hExp y - 1) H
          (ω (n, cyclicSite s hs i))

@[expose] noncomputable def polymerRowSquareError {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (s : Finset (LatticeSite d)) (hs : s.Nonempty)
    (n : ℕ+) (K : ℕ) : ℝ :=
  ∑ i ∈ Finset.range s.card,
    (polymerRowAverage hd ν β hExp ω n).coeff (cyclicSite s hs i) ^ 2 *
      (truncatedSquare (fun y => normalizedDisorderWeight ν β hExp y - 1) K
          (ω (n, cyclicSite s hs i)) -
        ∫ y, truncatedSquare (fun z => normalizedDisorderWeight ν β hExp z - 1) K y ∂ν)

theorem polymerRevealRow_energy_difference_box {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n : ℕ+) (N : ℕ) (hn : n.val ≤ N) :
    kernelEnergy (endpointPartitionKernel hd ν β hExp ω n.val - polymerRowAverage hd ν β hExp ω n) =
      polymerRowSquareSum hd ν β hExp ω (latticeBox d N) (latticeBox_nonempty d N) n := by
  let s := latticeBox d N
  let hs := latticeBox_nonempty d N
  have h := finite_reveal_energy (fun i => polymerRevealRow hd ν β hExp ω s n i)
    (cyclicSite s hs) (fun i => (polymerRowAverage hd ν β hExp ω n).coeff (cyclicSite s hs i) *
      (normalizedDisorderWeight ν β hExp (ω (n, cyclicSite s hs i)) - 1)) s.card
    (cyclicSite_injOn_range s hs) (polymerRevealRow_step hd ν β hExp ω s hs n)
  simpa only [s, hs, polymerRevealRow_full_box hd ν β hExp ω n N hn,
    polymerRevealRow_zero, polymerRowSquareSum] using h

theorem polymerRow_truncated_square {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n : ℕ+) (N K : ℕ) (hn : n.val ≤ N) :
    (∫ y, truncatedSquare (fun z => normalizedDisorderWeight ν β hExp z - 1) K y ∂ν) *
      kernelEnergy (polymerRowAverage hd ν β hExp ω n) ≤
        polymerRowSquareSum hd ν β hExp ω (latticeBox d N) (latticeBox_nonempty d N) n -
          polymerRowSquareError hd ν β hExp ω (latticeBox d N) (latticeBox_nonempty d N) n K := by
  let s := latticeBox d N
  let hs := latticeBox_nonempty d N
  let a := polymerRowAverage hd ν β hExp ω n
  let x := cyclicSite s hs
  let f := fun y => normalizedDisorderWeight ν β hExp y - 1
  let v := ∫ y, truncatedSquare f K y ∂ν
  have hcover : a.coeff.support ⊆ (Finset.range s.card).image x := by
    rw [cyclicSite_image_range]
    exact polymerRowAverage_support_box hd ν β hExp ω n N hn
  have he := kernelEnergy_eq_enumerated_sum a s.card x (cyclicSite_injOn_range s hs) hcover
  change v * kernelEnergy a ≤
    (∑ i ∈ Finset.range s.card, (a.coeff (x i) * f (ω (n, x i))) ^ 2) -
      (∑ i ∈ Finset.range s.card, a.coeff (x i) ^ 2 * (truncatedSquare f K (ω (n, x i)) - v))
  apply le_sub_iff_add_le.mpr
  rw [he, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (truncatedSquare_le_square f K (ω (n, x i)))
    (sq_nonneg (a.coeff (x i)))
  nlinarith only [h]

theorem polymerRow_green_drift {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n n₀ : ℕ+) (N H : ℕ) (hn : n.val ≤ N) (ε : ℝ)
    (hε : 8 * (n₀ : ℝ) * upperTailMean ν (fun y => normalizedDisorderWeight ν β hExp y - 1) H ≤ ε) :
    (finiteCollisionGreen hd n₀ - ε) *
        polymerRowSquareSum hd ν β hExp ω (latticeBox d N) (latticeBox_nonempty d N) n -
      (1 + ε) * kernelEnergy (polymerRowAverage hd ν β hExp ω n) +
      polymerRowLinearError hd ν β hExp ω (latticeBox d N) (latticeBox_nonempty d N) n n₀ H ≤
        kernelPotential (finiteWalkGreenKernel hd n₀.val) (endpointPartitionKernel hd ν β hExp ω n.val) -
          kernelPotential (finiteWalkGreenKernel hd n₀.val) (endpointPartitionKernel hd ν β hExp ω (n.val - 1)) := by
  let s := latticeBox d N
  let hs := latticeBox_nonempty d N
  let a := polymerRowAverage hd ν β hExp ω n
  let z := fun i => polymerRevealRow hd ν β hExp ω s n i
  let x := cyclicSite s hs
  let f := fun y => normalizedDisorderWeight ν β hExp y - 1
  let r := upperTailMean ν f H
  let g := finiteWalkGreenKernel hd n₀.val
  have hcover : a.coeff.support ⊆ (Finset.range s.card).image x := by
    rw [cyclicSite_image_range]
    exact polymerRowAverage_support_box hd ν β hExp ω n N hn
  have hraw := finite_reveal_upper_cutoff_drift g a s.card x z
    (fun i => f (ω (n, x i))) (fun i => centeredUpperTruncation ν f H (ω (n, x i))) r ε
    (cyclicSite_injOn_range s hs) hcover (finiteWalkGreenKernel_nonneg hd _)
    (kernelReflect_finiteWalkGreenKernel hd _) (polymerRowAverage_nonneg hd ν β hExp ω n)
    (fun i _ => polymerRevealRow_nonneg hd ν β hExp ω s n i)
    (polymerRevealRow_zero hd ν β hExp ω s n)
    (polymerRevealRow_step hd ν β hExp ω s hs n)
    (by
      intro i _ y
      change (polymerRevealRow hd ν β hExp ω s n i).coeff y ≤
        (a + polymerRevealRow hd ν β hExp ω (latticeBox d N) n (latticeBox d N).card).coeff y
      rw [polymerRevealRow_full_box hd ν β hExp ω n N hn]
      exact polymerRevealRow_envelope hd ν β hExp ω s n i y)
    (fun i _ => centeredUpperTruncation_le_with_tail ν f H (ω (n, x i)))
    (upperTailMean_nonneg ν f H) (by simpa only [g, kernelMass_finiteWalkGreenKernel] using hε)
  change ((finiteWalkGreenKernel hd n₀.val).coeff 0 - ε) *
      polymerRowSquareSum hd ν β hExp ω s hs n - ε * kernelEnergy a +
      polymerRowLinearError hd ν β hExp ω s hs n n₀ H ≤
        kernelPotential g (polymerRevealRow hd ν β hExp ω s n s.card) - kernelPotential g a at hraw
  rw [finiteWalkGreenKernel_diagonal, polymerRevealRow_full_box hd ν β hExp ω n N hn] at hraw
  have havg := finiteWalkGreen_potential_averaging_lower hd n₀.val
    (endpointPartitionKernel hd ν β hExp ω (n.val - 1))
  change -kernelEnergy a ≤ kernelPotential g a -
    kernelPotential g (endpointPartitionKernel hd ν β hExp ω (n.val - 1)) at havg
  change (finiteCollisionGreen hd n₀ - ε) * polymerRowSquareSum hd ν β hExp ω s hs n -
    (1 + ε) * kernelEnergy a + polymerRowLinearError hd ν β hExp ω s hs n n₀ H ≤
      kernelPotential g (endpointPartitionKernel hd ν β hExp ω n.val) -
        kernelPotential g (endpointPartitionKernel hd ν β hExp ω (n.val - 1))
  linarith only [hraw, havg]

end
end LeanPractice.PathOverlap.Internal
