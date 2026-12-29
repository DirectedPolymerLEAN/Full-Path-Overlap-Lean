module

public import LeanPractice.PathOverlap.Internal.PolymerRevealMeasurability
public import LeanPractice.PathOverlap.Internal.PolymerRevealDrift
import Mathlib.Tactic

/-! The two actual predictable coefficients in the manuscript's auxiliary errors. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace LeanPractice.PathOverlap.Internal
public section
variable {Ω : Type*} {d : ℕ}

@[expose] noncomputable def polymerLinearErrorCoefficient (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (s : Finset (LatticeSite d)) (hs : s.Nonempty)
    (n₀ : ℕ+) (r : ℕ) (z : Ω) : ℝ :=
  let n := revealRow ⟨s.card, Finset.card_pos.mpr hs⟩ r
  let x := cyclicSite s hs (r % s.card)
  2 * (polymerRowAverage hd ν β hExp (fun j => ω j z) n).coeff x *
    (finiteWalkGreenKernel hd n₀.val *
      polymerRevealRow hd ν β hExp (fun j => ω j z) s n (r % s.card)).coeff x

@[expose] noncomputable def polymerSquareErrorCoefficient (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (s : Finset (LatticeSite d)) (hs : s.Nonempty)
    (r : ℕ) (z : Ω) : ℝ :=
  let n := revealRow ⟨s.card, Finset.card_pos.mpr hs⟩ r
  let x := cyclicSite s hs (r % s.card)
  (polymerRowAverage hd ν β hExp (fun j => ω j z) n).coeff x ^ 2

theorem polymerLinearErrorCoefficient_nonneg (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (s : Finset (LatticeSite d)) (hs : s.Nonempty)
    (n₀ : ℕ+) (r : ℕ) (z : Ω) : 0 ≤ polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀ r z := by
  apply mul_nonneg
  · exact mul_nonneg (by norm_num) (polymerRowAverage_nonneg hd ν β hExp _ _ _)
  · exact finiteKernel_mul_nonneg _ _ (finiteWalkGreenKernel_nonneg hd n₀.val)
      (polymerRevealRow_nonneg hd ν β hExp _ s _ _) _

theorem polymerSquareErrorCoefficient_nonneg (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (s : Finset (LatticeSite d)) (hs : s.Nonempty)
    (r : ℕ) (z : Ω) : 0 ≤ polymerSquareErrorCoefficient hd ν β hExp ω s hs r z := sq_nonneg _

variable [mΩ : MeasurableSpace Ω]

theorem stronglyMeasurable_polymerLinearErrorCoefficient (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j))
    (s : Finset (LatticeSite d)) (hs : s.Nonempty) (n₀ : ℕ+) (N r : ℕ) (hr : r < N * s.card) :
    StronglyMeasurable[revealFiltration ω hMeas s hs N r]
      (polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀ r) := by
  change StronglyMeasurable[coordinateSigma ω (revealObserved s hs (min r (N * s.card)))] _
  rw [Nat.min_eq_left hr.le]
  let : MeasurableSpace Ω := coordinateSigma ω (revealObserved s hs r)
  let n := revealRow ⟨s.card, Finset.card_pos.mpr hs⟩ r
  let x := cyclicSite s hs (r % s.card)
  have ha := measurable_polymerRowAverage_before_reveal hd ν β hExp ω s hs r x
  have hz := fun y => measurable_polymerRevealRow_before_reveal hd ν β hExp ω s hs r y
  have hG := measurable_fixedKernel_mul_coeff (finiteWalkGreenKernel hd n₀.val)
    (fun z => polymerRevealRow hd ν β hExp (fun j => ω j z) s n (r % s.card)) hz x
  exact ((ha.const_mul 2).mul hG).stronglyMeasurable

theorem stronglyMeasurable_polymerSquareErrorCoefficient (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j))
    (s : Finset (LatticeSite d)) (hs : s.Nonempty) (N r : ℕ) (hr : r < N * s.card) :
    StronglyMeasurable[revealFiltration ω hMeas s hs N r]
      (polymerSquareErrorCoefficient hd ν β hExp ω s hs r) := by
  change StronglyMeasurable[coordinateSigma ω (revealObserved s hs (min r (N * s.card)))] _
  rw [Nat.min_eq_left hr.le]
  exact (measurable_polymerRowAverage_before_reveal hd ν β hExp ω s hs r
    (cyclicSite s hs (r % s.card))).stronglyMeasurable.pow 2


omit mΩ in
theorem polymerLinearErrorCoefficient_le (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (s : Finset (LatticeSite d)) (hs : s.Nonempty)
    (n₀ : ℕ+) (N r : ℕ) (hr : r < N * s.card) (z : Ω) :
    polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀ r z ≤
      2 * (n₀ : ℝ) * normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N *
        (polymerRowAverage hd ν β hExp (fun j => ω j z)
          (revealRow ⟨s.card, Finset.card_pos.mpr hs⟩ r)).coeff (cyclicSite s hs (r % s.card)) := by
  let n := revealRow ⟨s.card, Finset.card_pos.mpr hs⟩ r
  let x := cyclicSite s hs (r % s.card)
  let a := polymerRowAverage hd ν β hExp (fun j => ω j z) n
  let w := polymerRevealRow hd ν β hExp (fun j => ω j z) s n (r % s.card)
  let M := normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N
  have hn : n.val ≤ N := revealRow_le_of_lt _ r N hr
  have hw (y : LatticeSite d) : w.coeff y ≤ M :=
    polymerRevealRow_le_pointMax hd ν β hExp _ s n _ N hn y
  have hconv : (finiteWalkGreenKernel hd n₀.val * w).coeff x ≤ M * (n₀ : ℝ) := by
    rw [mul_comm (finiteWalkGreenKernel hd n₀.val) w]
    simpa only [kernelMass_finiteWalkGreenKernel] using
      finiteKernel_mul_le_mass w (finiteWalkGreenKernel hd n₀.val) M hw
        (finiteWalkGreenKernel_nonneg hd n₀.val) x
  have ha : 0 ≤ a.coeff x := polymerRowAverage_nonneg hd ν β hExp _ n x
  have h := mul_le_mul_of_nonneg_left hconv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha)
  change 2 * a.coeff x * (finiteWalkGreenKernel hd n₀.val * w).coeff x ≤
    2 * (n₀ : ℝ) * M * a.coeff x
  nlinarith only [h]

omit mΩ in
theorem polymerLinearErrorCoefficient_square_le (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (s : Finset (LatticeSite d)) (hs : s.Nonempty)
    (n₀ : ℕ+) (N r : ℕ) (hr : r < N * s.card) (z : Ω) :
    polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀ r z ^ 2 ≤
      4 * (n₀ : ℝ) ^ 2 * normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N ^ 2 *
        polymerSquareErrorCoefficient hd ν β hExp ω s hs r z := by
  have h := pow_le_pow_left₀ (polymerLinearErrorCoefficient_nonneg hd ν β hExp ω s hs n₀ r z)
    (polymerLinearErrorCoefficient_le hd ν β hExp ω s hs n₀ N r hr z) 2
  convert h using 1
  dsimp only [polymerSquareErrorCoefficient]
  ring

omit mΩ in
theorem polymerSquareErrorCoefficient_le (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (s : Finset (LatticeSite d)) (hs : s.Nonempty)
    (N r : ℕ) (hr : r < N * s.card) (z : Ω) :
    polymerSquareErrorCoefficient hd ν β hExp ω s hs r z ≤
      normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N ^ 2 := by
  let n := revealRow ⟨s.card, Finset.card_pos.mpr hs⟩ r
  let x := cyclicSite s hs (r % s.card)
  have hn : n.val ≤ N := revealRow_le_of_lt _ r N hr
  have h := averagedEndpointPartitionKernel_le_pointMax hd ν β hExp (fun j => ω j z)
    (n.val - 1) N (by omega) x
  exact pow_le_pow_left₀ (polymerRowAverage_nonneg hd ν β hExp _ n x) h 2

omit mΩ in
theorem polymerSquareErrorCoefficient_square_le (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (s : Finset (LatticeSite d)) (hs : s.Nonempty)
    (N r : ℕ) (hr : r < N * s.card) (z : Ω) :
    polymerSquareErrorCoefficient hd ν β hExp ω s hs r z ^ 2 ≤
      normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N ^ 2 *
        polymerSquareErrorCoefficient hd ν β hExp ω s hs r z := by
  calc
    _ = polymerSquareErrorCoefficient hd ν β hExp ω s hs r z *
      polymerSquareErrorCoefficient hd ν β hExp ω s hs r z := pow_two _
    _ ≤ _ := mul_le_mul_of_nonneg_right (polymerSquareErrorCoefficient_le hd ν β hExp ω s hs N r hr z)
      (polymerSquareErrorCoefficient_nonneg hd ν β hExp ω s hs r z)

end
end LeanPractice.PathOverlap.Internal
