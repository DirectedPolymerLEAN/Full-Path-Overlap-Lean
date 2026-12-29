module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.NormalizedCoarsePartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction
import LeanPractice.PathOverlap.Internal.PhaseAbsorption

/-!
Finite grouping of paths by their block endpoints, following Lacoin,
arXiv:0901.0699v3, (4.1)–(4.2), with the normalizer from (4.41).
The image of all walks is finite and independent of the environment.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem mem_coarseLatticeCell_iff {d : ℕ} (l : ℕ+) (x y : LatticeSite d) :
    x ∈ coarseLatticeCell l y ↔ (fun j => x j / (l.val : ℤ)) = y := by
  have hl : (0 : ℤ) < l.val := by exact_mod_cast l.property
  rw [funext_iff]
  unfold coarseLatticeCell
  simp only [Set.mem_ofPred_eq, Int.ediv_eq_iff_of_pos hl, add_mul, one_mul,
    mul_comm (l.val : ℤ)]

theorem normalizedCoarsePartitionFunction_nonneg {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n l : ℕ+) (m : ℕ)
    (Y : ↥(Finset.Icc (1 : ℕ) m) → LatticeSite d) :
    0 ≤ normalizedCoarsePartitionFunction hd ν β hExp ω n l m Y := by
  unfold normalizedCoarsePartitionFunction
  refine div_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg ?_))
    (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) _)
  intro s _
  exact ite_nonneg (Real.exp_pos _).le le_rfl

private theorem sqrt_sum_le {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Real.sqrt_zero, le_refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sqrt_add_le_sum _ _ (hf a) (Finset.sum_nonneg fun i _ => hf i)).trans
      (add_le_add le_rfl ih)

/-- The same finite set of labels works for every environment and every law
and temperature with a finite normalizer. -/
theorem exists_finset_coarse_partition_sums {d : ℕ} (hd : 0 < d)
    (n l : ℕ+) (m : ℕ) :
    ∃ T : Finset (↥(Finset.Icc (1 : ℕ) m) → LatticeSite d),
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
      (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
      (ω : ℕ+ × LatticeSite d → ℝ),
    let Z := normalizedCoarsePartitionFunction hd ν β hExp ω n l m
    let W := normalizedPartitionFunction hd ν β hExp ω (n.val * m)
    (∀ Y ∉ T, Z Y = 0) ∧ (∑ Y ∈ T, Z Y) = W ∧ HasSum Z W ∧
      Real.sqrt W ≤ ∑ Y ∈ T, Real.sqrt (Z Y) := by
  let label (s : WalkSteps d (n.val * m)) (k : ↥(Finset.Icc (1 : ℕ) m)) :
      LatticeSite d := fun j =>
    walkPositionAt hd s (n.val * k.val)
      (Nat.mul_le_mul_left n.val (Finset.mem_Icc.mp k.property).2) j / (l.val : ℤ)
  let T := Finset.univ.image label
  refine ⟨T, ?_⟩
  intro ν hν β hExp ω Z W
  have hmem (s : WalkSteps d (n.val * m)) : label s ∈ T :=
    Finset.mem_image_of_mem label (Finset.mem_univ s)
  have hlabel (s : WalkSteps d (n.val * m))
      (Y : ↥(Finset.Icc (1 : ℕ) m) → LatticeSite d) :
      (∀ k : ↥(Finset.Icc (1 : ℕ) m),
        walkPositionAt hd s (n.val * k.val)
          (Nat.mul_le_mul_left n.val (Finset.mem_Icc.mp k.property).2) ∈
          coarseLatticeCell l (Y k)) ↔ label s = Y := by
    simp only [mem_coarseLatticeCell_iff]
    exact funext_iff.symm
  have hoff : ∀ Y ∉ T, Z Y = 0 := by
    intro Y hY
    have hne (s : WalkSteps d (n.val * m)) : label s ≠ Y :=
      fun e => hY (e ▸ hmem s)
    simp only [Z, normalizedCoarsePartitionFunction, hlabel, hne, ite_false,
      Finset.sum_const_zero, mul_zero, zero_div]
  have hsum : (∑ Y ∈ T, Z Y) = W := by
    simp only [Z, normalizedCoarsePartitionFunction, hlabel, W,
      normalizedPartitionFunction, partitionFunction, ← Finset.sum_div,
      ← Finset.mul_sum, mul_div_assoc, ← Finset.sum_filter]
    rw [Finset.sum_fiberwise_of_maps_to (fun s _ => hmem s)]
  have hz : ∀ Y, 0 ≤ Z Y :=
    normalizedCoarsePartitionFunction_nonneg hd ν β hExp ω n l m
  refine ⟨hoff, hsum, ?_, ?_⟩
  · rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero hoff
  · rw [← hsum]
    exact sqrt_sum_le T Z hz

end
end LeanPractice.PathOverlap.Internal.LowTemperature
