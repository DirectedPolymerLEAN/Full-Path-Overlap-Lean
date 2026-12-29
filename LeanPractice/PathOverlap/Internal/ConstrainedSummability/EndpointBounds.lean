module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.BlockMomentBound
public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.BlockChains

/-! Sum the actual coarse bound over terminal-containing visited block sets.
The two substantive estimates remain explicit ordinary-helper premises. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem endpoint_bound_of_changed_averages
    (γ η C1 C2 : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hη : 0 ≤ η) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (m L : ℕ+) (K : ℝ)
    (hchanged : ∀ (I : Finset ℕ+) (hI : I ⊆ Finset.Icc (1 : ℕ+) m), m ∈ I →
      (∑ s : WalkSteps 3 (m.val * L.val),
        walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s I
          (fun k hk => Nat.mul_le_mul_right L.val
            (show k.val ≤ m.val from (Finset.mem_Icc.mp (hI hk)).2)) *
          walkPinningCoarsePartitionFunction (by decide : 0 < 3) (by decide : 3 ≤ 3)
            (1 + 1 / (L.val : ℝ)) L s I) / (6 : ℝ) ^ (m.val * L.val) ≤
        η ^ I.card * walkPinningRenewalBlockProbability (by decide : 0 < 3)
          (by decide : 3 ≤ 3) (m.val * L.val) L I)
    (hspacing : ∀ (I : Finset ℕ+), I ⊆ Finset.Icc (1 : ℕ+) m →
      walkPinningRenewalBlockProbability (by decide : 0 < 3) (by decide : 3 ≤ 3)
        (m.val * L.val) L I ≤ C1 * C2 ^ I.card * ∏ j ∈ I,
          (((j.val - (I.filter (fun i => i < j)).sup (fun i => i.val) : ℕ) : ℝ)) ^
            (-(7 / 5 : ℝ))) :
    (∑ s : WalkSteps 3 (m.val * L.val),
      (walkPinningRenewalConstrainedPartitionFunction (by decide : 0 < 3) (by decide : 3 ≤ 3)
        (1 + 1 / (L.val : ℝ)) s) ^ γ) / (6 : ℝ) ^ (m.val * L.val) ≤
      C1 ^ γ * finiteConstrainedChainSum
        (fun i j => (2 * (η * C2) ^ γ) * (((j - i : ℕ) : ℝ)) ^ (-(7 / 5 : ℝ) * γ)) m.val := by
  let z : ℝ := 1 + 1 / (L.val : ℝ)
  let q : ℕ → ℝ := fun n => (2 * (η * C2) ^ γ) * (n : ℝ) ^ (-(7 / 5 : ℝ) * γ)
  have hz : 0 ≤ z := by dsimp only [z]; positivity
  have hm := average_renewal_rpow_le_terminal_block_sum
    (by decide : 0 < 3) (by decide : 3 ≤ 3) hz hγ hγ1.le m L
  have hm' : (∑ s : WalkSteps 3 (m.val * L.val),
      (walkPinningRenewalConstrainedPartitionFunction (by decide : 0 < 3) (by decide : 3 ≤ 3)
        z s) ^ γ) / (6 : ℝ) ^ (m.val * L.val) ≤
      ∑ I ∈ (Finset.Icc (1 : ℕ+) m).powerset.filter (fun I => m ∈ I),
        (∑ s : WalkSteps 3 (m.val * L.val),
          (walkPinningCoarsePartitionFunction (by decide : 0 < 3) (by decide : 3 ≤ 3) z L s I) ^ γ) /
            (6 : ℝ) ^ (m.val * L.val) := by
    simpa only [Nat.cast_ofNat, show 2 * (3 : ℝ) = 6 by norm_num] using hm
  calc
    _ ≤ ∑ I ∈ (Finset.Icc (1 : ℕ+) m).powerset.filter (fun I => m ∈ I),
        (∑ s : WalkSteps 3 (m.val * L.val),
          (walkPinningCoarsePartitionFunction (by decide : 0 < 3) (by decide : 3 ≤ 3) z L s I) ^ γ) /
            (6 : ℝ) ^ (m.val * L.val) := hm'
    _ ≤ ∑ I ∈ (Finset.Icc (1 : ℕ+) m).powerset.filter (fun I => m ∈ I),
        C1 ^ γ * ∏ j ∈ I, q (j.val - (I.filter (fun i => i < j)).sup (fun i => i.val)) := by
      apply Finset.sum_le_sum
      intro I hI
      obtain ⟨hI', hterminal⟩ := Finset.mem_filter.mp hI
      have hsub := Finset.mem_powerset.mp hI'
      exact coarse_moment_bound_of_changed_average γ η C1 C2 hγ hγ1 hη hC1 hC2 m L K I
        (fun k hk => Nat.mul_le_mul_right L.val
          (show k.val ≤ m.val from (Finset.mem_Icc.mp (hsub hk)).2))
        (hchanged I hsub hterminal) (hspacing I hsub)
    _ = C1 ^ γ * (∑ I ∈ (Finset.Icc (1 : ℕ+) m).powerset.filter (fun I => m ∈ I),
        ∏ j ∈ I, q (j.val - (I.filter (fun i => i < j)).sup (fun i => i.val))) := by
      rw [Finset.mul_sum]
    _ = _ := by rw [terminal_block_gap_sum_eq_chain_sum q m]

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
