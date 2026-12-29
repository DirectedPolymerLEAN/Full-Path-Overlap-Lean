module

public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import DirectedPolymer.Foundations.PointToPlanePartitionFunctionSum
public import DirectedPolymer.Foundations.GibbsFactor
public import LeanPractice.PathOverlap.Frozen.Revised.PartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.PointToPointPartitionFunction
public import Mathlib.Basic.ENNReal.BigOperators
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ENNReal NNReal

namespace LeanPractice.PathOverlap.Internal.LibraryComparison
@[expose] public section

/-- A signed coordinate direction, represented as an integer lattice increment. -/
def signedIncrement {d : ℕ+} (u : Fin (d : ℕ) × Bool) : DirectedPolymer.LatticeSite d :=
  fun i => if i = u.1 then (if u.2 then (1 : ℤ) else -1) else 0

/-- The paper's finite signed-direction path, represented by its increments. -/
def encodedWalk {d : ℕ+} {n : ℕ} (s : WalkSteps (d : ℕ) n) :
    DirectedPolymer.PathIncrements d n := fun j => signedIncrement (s j)

theorem signedIncrement_injective {d : ℕ+} :
    Function.Injective (signedIncrement (d := d)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hij : i = j := by
    by_contra hij
    have hc := congrFun h i
    cases b <;> cases c <;> simp [signedIncrement, hij] at hc
  subst j
  have hc := congrFun h i
  cases b <;> cases c <;> simp_all [signedIncrement]

theorem encodedWalk_injective {d : ℕ+} {n : ℕ} :
    Function.Injective (encodedWalk (d := d) (n := n)) := by
  intro s t h
  funext j
  exact signedIncrement_injective (congrFun h j)

theorem simpleSymmetric_support_encoded {d : ℕ+} {z : DirectedPolymer.LatticeSite d}
    (hz : DirectedPolymer.simpleSymmetricStepDistribution d z ≠ 0) :
    ∃ u : Fin (d : ℕ) × Bool, signedIncrement u = z := by
  have hm := (DirectedPolymer.simpleSymmetricStepDistribution d).mem_support_iff z |>.2 hz
  unfold DirectedPolymer.simpleSymmetricStepDistribution at hm
  rw [PMF.mem_support_ofFinset_iff] at hm
  obtain ⟨u, _, hu⟩ := Finset.mem_image.1 hm.1
  exact ⟨u, hu⟩

theorem reference_nonzero_encoded {d : ℕ+} {n : ℕ}
    (a : DirectedPolymer.PathIncrements d n)
    (ha : DirectedPolymer.referencePathProbability
      (DirectedPolymer.simpleSymmetricStepDistribution d) a ≠ 0) :
    ∃ s : WalkSteps (d : ℕ) n, encodedWalk s = a := by
  have hstep (j : Fin n) : ∃ u : Fin (d : ℕ) × Bool, signedIncrement u = a j :=
    simpleSymmetric_support_encoded
      (Finset.prod_ne_zero_iff.1 ha j (Finset.mem_univ j))
  choose s hs using hstep
  exact ⟨s, funext hs⟩

theorem encoded_position {d : ℕ+} {n : ℕ} (s : WalkSteps (d : ℕ) n)
    (k : ℕ) (hk : k ≤ n) :
    DirectedPolymer.pathPosition 0 n 0 (encodedWalk s) ⟨k, Nat.zero_le k, hk⟩ =
      walkPositionAt d.property s k hk := by
  classical
  unfold DirectedPolymer.pathPosition walkPositionAt
  funext i
  simp only [zero_add, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [encodedWalk, signedIncrement, ite_apply, Pi.zero_apply]
  have htime : j.val + 1 ≤ k ↔ j.val < k := by omega
  simp only [htime]
  simp only [eq_comm (a := i) (b := (s j).1), ite_and]

/-- The two finite index types both enumerate actual arrival times 1,...,n. -/
def arrivalIndexEquiv (n : ℕ) : Fin n ≃ ↥(Finset.Icc (1 : ℕ) n) where
  toFun j := ⟨j.val + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  invFun k := ⟨k.val - 1, by have h := Finset.mem_Icc.1 k.property; omega⟩
  left_inv j := by apply Fin.ext; simp
  right_inv k := by apply Subtype.ext; have h := Finset.mem_Icc.1 k.property; dsimp; omega

theorem encoded_referenceProbability {d : ℕ+} {n : ℕ} (s : WalkSteps (d : ℕ) n) :
    DirectedPolymer.referencePathProbability (DirectedPolymer.simpleSymmetricStepDistribution d)
      (encodedWalk s) = (((2 * (d : ℕ) : ℕ) : ℝ≥0∞)⁻¹) ^ n := by
  classical
  unfold DirectedPolymer.referencePathProbability
  have hstep (j : Fin n) :
      DirectedPolymer.simpleSymmetricStepDistribution d (encodedWalk s j) =
        ((2 * (d : ℕ) : ℕ) : ℝ≥0∞)⁻¹ := by
    change (if (∑ i : Fin (d : ℕ), ((signedIncrement (s j)) i).natAbs) = 1 then _ else 0) = _
    rcases s j with ⟨i, b⟩
    cases b <;> simp [signedIncrement, apply_ite]
  simp only [hstep, Finset.prod_const, Finset.card_univ, Fintype.card_fin]


theorem encoded_pathWeight {d : ℕ+} {n : ℕ} (β : ℝ≥0)
    (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (s : WalkSteps (d : ℕ) n) :
    (DirectedPolymer.pathWeight (DirectedPolymer.gibbsFactor (β : ℝ) ω)
      0 n (Nat.zero_le n) 0 (encodedWalk s)).val = polymerPathWeight d.property β ω s := by
  classical
  simp only [DirectedPolymer.pathWeight, DirectedPolymer.gibbsFactor,
    Nat.sub_zero, Nat.zero_add, polymerPathWeight]
  rw [← Real.exp_sum, ← Finset.mul_sum]
  congr 1
  congr 1
  apply Fintype.sum_equiv (arrivalIndexEquiv n)
  intro j
  apply congrArg ω
  apply Prod.ext
  · rfl
  · exact encoded_position s (j.val + 1) (by omega)


theorem encoded_unnormalizedWeight {d : ℕ+} {n : ℕ} (β : ℝ≥0)
    (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (s : WalkSteps (d : ℕ) n) :
    DirectedPolymer.unnormalizedPolymerWeight
      (DirectedPolymer.simpleSymmetricStepDistribution d)
      (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 (encodedWalk s) =
    ENNReal.ofReal (polymerPathWeight d.property β ω s / (2 * ((d : ℕ) : ℝ)) ^ n) := by
  have hbase : 0 < 2 * ((d : ℕ) : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.2 d.property)
  have hcast : ENNReal.ofReal (2 * ((d : ℕ) : ℝ)) = ((2 * (d : ℕ) : ℕ) : ℝ≥0∞) := by
    have heq : 2 * ((d : ℕ) : ℝ) = ((2 * (d : ℕ) : ℕ) : ℝ) := by push_cast; rfl
    rw [heq, ENNReal.ofReal_natCast]
  unfold DirectedPolymer.unnormalizedPolymerWeight
  rw [encoded_referenceProbability, encoded_pathWeight,
    ENNReal.ofReal_div_of_pos (pow_pos hbase n), ENNReal.ofReal_pow hbase.le, hcast]
  simp only [Nat.sub_zero, div_eq_mul_inv, ENNReal.inv_pow, mul_comm]

/-- Reindex an extended nonnegative path sum by all finite signed-direction paths. -/
theorem sum_encoded {d : ℕ+} {n : ℕ}
    (F : DirectedPolymer.PathIncrements d n → ℝ≥0∞)
    (hzero : ∀ a, DirectedPolymer.referencePathProbability
      (DirectedPolymer.simpleSymmetricStepDistribution d) a = 0 → F a = 0) :
    (∑' a, F a) = ∑ s : WalkSteps (d : ℕ) n, F (encodedWalk s) := by
  classical
  have hs : Function.support F ⊆ Set.range (encodedWalk (d := d) (n := n)) := by
    intro a ha
    apply reference_nonzero_encoded a
    intro hz
    exact ha (hzero a hz)
  simpa only [tsum_fintype] using
    ((encodedWalk_injective (d := d) (n := n)).tsum_eq hs).symm


theorem pointToPlane_comparison {d : ℕ+} (β : ℝ≥0)
    (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (n : ℕ) :
    DirectedPolymer.pointToPlanePartitionFunction
      (DirectedPolymer.simpleSymmetricStepDistribution d)
      (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 =
    ENNReal.ofReal (partitionFunction d.property β ω n) := by
  classical
  have hnonneg (s : WalkSteps (d : ℕ) n) :
      0 ≤ polymerPathWeight d.property β ω s / (2 * ((d : ℕ) : ℝ)) ^ n :=
    div_nonneg (Real.exp_pos _).le (pow_nonneg (by positivity) n)
  calc
    _ = ∑ s : WalkSteps (d : ℕ) n, DirectedPolymer.unnormalizedPolymerWeight
        (DirectedPolymer.simpleSymmetricStepDistribution d)
        (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 (encodedWalk s) := by
      rw [DirectedPolymer.pointToPlanePartitionFunction_eq_tsum]
      apply sum_encoded
      intro a ha
      simp only [DirectedPolymer.unnormalizedPolymerWeight, ha, zero_mul]
    _ = ∑ s : WalkSteps (d : ℕ) n,
        ENNReal.ofReal (polymerPathWeight d.property β ω s / (2 * ((d : ℕ) : ℝ)) ^ n) := by
      apply Finset.sum_congr rfl
      intro s _
      exact encoded_unnormalizedWeight β ω s
    _ = ENNReal.ofReal (∑ s : WalkSteps (d : ℕ) n,
        polymerPathWeight d.property β ω s / (2 * ((d : ℕ) : ℝ)) ^ n) :=
      (ENNReal.ofReal_sum_of_nonneg (fun s _ => hnonneg s)).symm
    _ = ENNReal.ofReal (partitionFunction d.property β ω n) := by
      congr 1
      unfold partitionFunction
      rw [Finset.sum_div]
      apply Finset.sum_congr
      · apply Finset.ext
        intro s
        constructor <;> intro _ <;> exact Finset.mem_univ _
      · intro s _
        rfl


theorem pointToPoint_comparison {d : ℕ+} (β : ℝ≥0)
    (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (n : ℕ)
    (y : DirectedPolymer.LatticeSite d) :
    DirectedPolymer.pointToPointPartitionFunction
      (DirectedPolymer.simpleSymmetricStepDistribution d)
      (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 y =
    ENNReal.ofReal (pointToPointPartitionFunction d.property β ω n y) := by
  classical
  let F (a : DirectedPolymer.PathIncrements d n) : ℝ≥0∞ :=
    if DirectedPolymer.pathPosition 0 n 0 a ⟨n, Nat.zero_le n, le_rfl⟩ = y then
      DirectedPolymer.unnormalizedPolymerWeight
        (DirectedPolymer.simpleSymmetricStepDistribution d)
        (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 a else 0
  let G (s : WalkSteps (d : ℕ) n) : ℝ :=
    (if walkPositionAt d.property s n le_rfl = y then polymerPathWeight d.property β ω s else 0) /
      (2 * ((d : ℕ) : ℝ)) ^ n
  have hnonneg (s : WalkSteps (d : ℕ) n) : 0 ≤ G s := by
    apply div_nonneg
    · split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    · exact pow_nonneg (by positivity) n
  have hterm (s : WalkSteps (d : ℕ) n) : F (encodedWalk s) = ENNReal.ofReal (G s) := by
    dsimp only [F, G]
    rw [encoded_position s n le_rfl]
    by_cases h : walkPositionAt d.property s n le_rfl = y
    · simp only [ite_eq_left h, encoded_unnormalizedWeight]
    · simp only [ite_eq_right h, zero_div, ENNReal.ofReal_zero]
  calc
    _ = ∑' a, F a := rfl
    _ = ∑ s : WalkSteps (d : ℕ) n, F (encodedWalk s) := by
      apply sum_encoded
      intro a ha
      simp only [F, DirectedPolymer.unnormalizedPolymerWeight, ha, zero_mul, ite_self]
    _ = ∑ s : WalkSteps (d : ℕ) n, ENNReal.ofReal (G s) := by
      apply Finset.sum_congr rfl
      intro s _
      exact hterm s
    _ = ENNReal.ofReal (∑ s : WalkSteps (d : ℕ) n, G s) :=
      (ENNReal.ofReal_sum_of_nonneg (fun s _ => hnonneg s)).symm
    _ = ENNReal.ofReal (pointToPointPartitionFunction d.property β ω n y) := by
      congr 1
      dsimp only [G]
      rw [← Finset.sum_div]
      unfold pointToPointPartitionFunction
      apply congrArg (fun r : ℝ => r / (2 * ((d : ℕ) : ℝ)) ^ n)
      apply Finset.sum_congr
      · apply Finset.ext
        intro s
        constructor <;> intro _ <;> exact Finset.mem_univ _
      · intro s _
        by_cases h : walkPositionAt d.property s n le_rfl = y
        · simp only [ite_eq_left h]
        · simp only [ite_eq_right h]

end
end LeanPractice.PathOverlap.Internal.LibraryComparison
