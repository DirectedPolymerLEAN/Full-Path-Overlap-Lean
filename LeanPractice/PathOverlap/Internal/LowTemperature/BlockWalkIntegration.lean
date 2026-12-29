module

public import LeanPractice.PathOverlap.LibraryComparison.SimpleSymmetricPartitionFunctions
public import DirectedPolymer.RandomEnvironment.PathTiltedDisorderMeasure
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments

/-! Interchange the finite signed-walk sum and the nonnegative integral
in the one-block estimate. The starting site is allowed to vary within a cell. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical BigOperators
namespace LeanPractice.PathOverlap.Internal
open LibraryComparison
private theorem swap_integral {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (g : Ω → ℝ≥0∞) (hg : Measurable g) (c : ℝ≥0∞)
    (f : ι → Ω → ℝ≥0∞) (hf : ∀ s, Measurable (f s)) :
    (∫⁻ η, g η * ∑ s, c * f s η ∂P) =
      c * ∑ s, ∫⁻ η, g η ∂(P.withDensity (f s)) := by
  simp_rw [Finset.mul_sum]
  rw [lintegral_finsetSum Finset.univ (f := fun s η => g η * (c * f s η)) (fun s _ => hg.mul (measurable_const.mul (hf s)))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ (hf s) hg,
    ← lintegral_const_mul c (show Measurable (f s * g) from (hf s).mul hg)]
  apply lintegral_congr
  intro η
  exact (mul_comm _ _).trans (mul_assoc _ _ _)

private theorem weighted_sum {d : ℕ+}
    (w : ℕ+ × DirectedPolymer.LatticeSite d → {r : ℝ // 0 < r})
    (n : ℕ) (x : LatticeSite d) :
    DirectedPolymer.pointToPlanePartitionFunction (DirectedPolymer.simpleSymmetricStepDistribution d)
      w 0 n (Nat.zero_le _) x =
      ∑ s : WalkSteps d n, (((2 * d.val : ℕ) : ℝ≥0∞)⁻¹) ^ n * ENNReal.ofReal
        (DirectedPolymer.pathWeight w 0 n (Nat.zero_le _) x (encodedWalk (d := d) s)).val := by
  rw [DirectedPolymer.pointToPlanePartitionFunction_eq_tsum]
  let p := DirectedPolymer.simpleSymmetricStepDistribution d
  let F := DirectedPolymer.unnormalizedPolymerWeight p w 0 n (Nat.zero_le _) x
  have hzero (a : DirectedPolymer.PathIncrements d n)
      (ha : DirectedPolymer.referencePathProbability p a = 0) : F a = 0 := by
    simp only [F, DirectedPolymer.unnormalizedPolymerWeight, ha, zero_mul]
  refine Eq.trans (sum_encoded (d := d) (n := n) F hzero) ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [F, p, DirectedPolymer.unnormalizedPolymerWeight, encoded_referenceProbability, Nat.sub_zero]

public section

theorem lintegral_weighted_walk_eq_sum {d : ℕ+}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure ((ℕ+ × LatticeSite d) → ℝ)) (n : ℕ) (x : LatticeSite d)
    (g : ((ℕ+ × LatticeSite d) → ℝ) → ℝ) (hg : Measurable g) :
    (∫⁻ η, ENNReal.ofReal (g η) * DirectedPolymer.normalizedPointToPlanePartitionFunction
      (DirectedPolymer.simpleSymmetricStepDistribution d) ν β hExp η 0 n (Nat.zero_le _) x ∂P) =
    (((2 * d.val : ℕ) : ℝ≥0∞)⁻¹) ^ n *
      ∑ s : WalkSteps d n, ∫⁻ η, ENNReal.ofReal (g η)
        ∂(DirectedPolymer.pathTiltedDisorderMeasure ν β hExp P (fun j η => η j)
          0 n (Nat.zero_le _) x (encodedWalk (d := d) s)) := by
  let p := DirectedPolymer.simpleSymmetricStepDistribution d
  let c := (((2 * d.val : ℕ) : ℝ≥0∞)⁻¹) ^ n
  let f := fun (s : WalkSteps d n) (η : (ℕ+ × LatticeSite d) → ℝ) =>
    ENNReal.ofReal (DirectedPolymer.pathWeight (DirectedPolymer.normalizedGibbsFactor ν β hExp η)
      0 n (Nat.zero_le _) x (encodedWalk (d := d) s)).val
  have hf (s : WalkSteps d n) : Measurable (f s) :=
    DirectedPolymer.Internal.normalized_pathWeight_measurable ν β hExp (fun j (η : (ℕ+ × LatticeSite d) → ℝ) => η j)
      0 n (Nat.zero_le _) (fun j _ _ => measurable_pi_apply j) x (encodedWalk (d := d) s)
  have hsum (η : (ℕ+ × LatticeSite d) → ℝ) :
      DirectedPolymer.normalizedPointToPlanePartitionFunction p ν β hExp η
        0 n (Nat.zero_le _) x = ∑ s : WalkSteps d n, c * f s η := by
    exact (DirectedPolymer.Internal.normalized_pointToPlane_eq p ν β hExp η 0 n
      (Nat.zero_le _) x).trans (weighted_sum (d := d) _ n x)
  have hm : Measurable (fun η => ENNReal.ofReal (g η)) := hg.ennreal_ofReal
  refine Eq.trans ?_ (swap_integral P _ hm c f hf)
  apply lintegral_congr
  intro η
  exact congrArg (fun q => ENNReal.ofReal (g η) * q) (hsum η)

end
end LeanPractice.PathOverlap.Internal
