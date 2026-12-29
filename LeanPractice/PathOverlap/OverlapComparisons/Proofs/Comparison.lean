module
public import LeanPractice.PathOverlap.LibraryComparison.PointToPlane
public import LeanPractice.PathOverlap.Frozen.Revised.PolymerVisitProbability
public import LeanPractice.PathOverlap.Frozen.Revised.ExpectedIntervalOverlap
public import LeanPractice.PathOverlap.Frozen.Revised.ConditionalOverlap
public import DirectedPolymer.FiniteVolume.ExpectedIntervalOverlap
public import DirectedPolymer.FiniteVolume.ConditionalOverlap

set_option autoImplicit false
open scoped ENNReal NNReal Classical BigOperators
namespace LeanPractice.PathOverlap.Internal.LibraryComparison.Internal.OverlapComparisons.Proofs
public section

theorem P1 : (
∀ {d : ℕ+} (β : ℝ≥0) (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (N : ℕ),
  let p := DirectedPolymer.simpleSymmetricStepDistribution d
  let w := DirectedPolymer.gibbsFactor (β : ℝ) ω
  ∃ hf : DirectedPolymer.pointToPlanePartitionFunction p w 0 N (Nat.zero_le N) 0 ≠ ∞,
    ∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) (y : DirectedPolymer.LatticeSite d),
      DirectedPolymer.polymerVisitProbability p w 0 N (Nat.zero_le N) 0 hf
        ⟨k, Nat.zero_le k, hk.2⟩ y =
      LeanPractice.PathOverlap.polymerVisitProbability d.property β ω k hk y
) := by
  intro d β ω N p w
  have hz : DirectedPolymer.pointToPlanePartitionFunction p w 0 N (Nat.zero_le N) 0 =
      ENNReal.ofReal (partitionFunction d.property β ω N) :=
    pointToPlane_comparison β ω N
  have hf : DirectedPolymer.pointToPlanePartitionFunction p w 0 N (Nat.zero_le N) 0 ≠ ∞ :=
    hz ▸ ENNReal.ofReal_ne_top
  refine ⟨hf, ?_⟩
  -- The same reference factor occurs in the numerator and the partition function.
  have mass (s : WalkSteps (d : ℕ) N) :
      (DirectedPolymer.polymerMeasure p w 0 N (Nat.zero_le N) 0 hf
        (encodedWalk (d := d) s)).toReal = polymerPathProbability d.property β ω N s := by
    have hpos : 0 < partitionFunction d.property β ω N := by
      apply ENNReal.ofReal_pos.mp
      rw [← hz]
      exact DirectedPolymer.pointToPlanePartitionFunction_pos _ _ _ _ _ _
    have hbase : 0 < (2 * ((d : ℕ) : ℝ)) ^ N :=
      pow_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr d.property)) N
    rw [DirectedPolymer.polymerMeasure, PMF.normalize_apply,
      ← DirectedPolymer.pointToPlanePartitionFunction_eq_tsum, hz, ← div_eq_mul_inv,
      ENNReal.toReal_div, ENNReal.toReal_ofReal hpos.le]
    dsimp only [p, w]
    have hweight : 0 ≤ polymerPathWeight d.property β ω s := (Real.exp_pos _).le
    rw [encoded_unnormalizedWeight, ENNReal.toReal_ofReal
      (div_nonneg hweight hbase.le)]
    unfold partitionFunction polymerPathProbability
    exact div_div_div_cancel_right₀ hbase.ne' _ _
  intro k hk y
  unfold DirectedPolymer.polymerVisitProbability polymerVisitProbability
  rw [PMF.map_apply]
  erw [sum_encoded (d := d) (n := N) _]
  · rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro s _
      rw [encoded_position s k hk.2]
      split
      · next h =>
          rw [mass]
          exact (ite_eq_left h.symm).symm
      · next h =>
          rw [ENNReal.toReal_zero]
          exact (ite_eq_right (Ne.symm h)).symm
    · intro s _
      split
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top
  · intro a ha
    simp only [DirectedPolymer.polymerMeasure, PMF.normalize_apply,
      DirectedPolymer.unnormalizedPolymerWeight, p, ha, zero_mul, ite_self]

theorem P2 : (
∀ {d : ℕ+} (β : ℝ≥0) (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (N : ℕ),
  let p := DirectedPolymer.simpleSymmetricStepDistribution d
  let w := DirectedPolymer.gibbsFactor (β : ℝ) ω
  ∃ hf : DirectedPolymer.pointToPlanePartitionFunction p w 0 N (Nat.zero_le N) 0 ≠ ∞,
    ∀ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N),
      DirectedPolymer.expectedIntervalOverlap p w 0 N (Nat.zero_le N) 0 hf
        a b (Nat.zero_le a) hab hb =
      LeanPractice.PathOverlap.expectedIntervalOverlap d.property β ω a b ha hab hb
) := by
  intro d β ω N p w
  obtain ⟨hf, hvisit⟩ := P1 β ω N
  refine ⟨hf, ?_⟩
  intro a b ha hab hb
  unfold DirectedPolymer.expectedIntervalOverlap expectedIntervalOverlap
  apply congrArg (fun z : ℝ => z / ((Finset.Icc a b).card : ℝ))
  apply Finset.sum_congr rfl
  intro k _
  have hk : 1 ≤ k.val ∧ k.val ≤ N :=
    ⟨ha.trans (Finset.mem_Icc.mp k.property).1, (Finset.mem_Icc.mp k.property).2.trans hb⟩
  -- Outside the image of the finite path space, every visit indicator is zero.
  simp only [p, w, hvisit k.val hk]
  apply tsum_eq_sum
  intro y hy
  have hzero : polymerVisitProbability d.property β ω k.val hk y = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    exact ite_eq_right (fun h => hy (Finset.mem_image.mpr ⟨s, hs, h⟩))
  rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

theorem P3 : (
∀ {d : ℕ+} (β : ℝ≥0) (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (N : ℕ),
  let p := DirectedPolymer.simpleSymmetricStepDistribution d
  let w := DirectedPolymer.gibbsFactor (β : ℝ) ω
  ∃ hf : DirectedPolymer.pointToPlanePartitionFunction p w 0 N (Nat.zero_le N) 0 ≠ ∞,
    ∀ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
      (s : WalkSteps (d : ℕ) N),
      DirectedPolymer.conditionalOverlap p w 0 N (Nat.zero_le N) 0 hf
        a b (Nat.zero_le a) hab hb (encodedWalk (d := d) s) =
      LeanPractice.PathOverlap.conditionalOverlap d.property β ω a b ha hab hb s
) := by
  intro d β ω N p w
  obtain ⟨hf, hvisit⟩ := P1 β ω N
  refine ⟨hf, ?_⟩
  intro a b ha hab hb s
  unfold DirectedPolymer.conditionalOverlap conditionalOverlap
  apply congrArg (fun z : ℝ => z / ((Finset.Icc a b).card : ℝ))
  apply Finset.sum_congr rfl
  intro k _
  have hk : 1 ≤ k.val ∧ k.val ≤ N :=
    ⟨ha.trans (Finset.mem_Icc.mp k.property).1, (Finset.mem_Icc.mp k.property).2.trans hb⟩
  rw [encoded_position s k.val hk.2]
  exact hvisit k.val hk _

end
end LeanPractice.PathOverlap.Internal.LibraryComparison.Internal.OverlapComparisons.Proofs
