module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalBlockProbability
public import LeanPractice.PathOverlap.WalkPinningCoarseGraining
import LeanPractice.PathOverlap.Internal.FinitePartition
import LeanPractice.PathOverlap.Internal.PathConcatenation
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal
public section

/-- The complete finite inter-arrival product on the already approved physical times. -/
@[expose] noncomputable def renewalChainWeight {N : ℕ} (K : ℕ → ℝ)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) : ℝ :=
  ∏ k ∈ A, K (k.val - (walkPinningPreviousMarkedTime A k).val)

theorem renewalChainWeight_empty {N : ℕ} (K : ℕ → ℝ) :
    renewalChainWeight (N := N) K ∅ = 1 := by
  simp only [renewalChainWeight, Finset.prod_empty]

theorem renewalChainWeight_insert_largest {N : ℕ} (K : ℕ → ℝ)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (k : ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ j ∈ A, j.val < k.val) :
    renewalChainWeight K (insert k A) = K (k.val - A.sup (fun j => j.val)) * renewalChainWeight K A := by
  have hk : k ∉ A := fun hk => (lt_irrefl k.val) (hA k hk)
  unfold renewalChainWeight
  rw [Finset.prod_insert hk, walkPinningPreviousMarkedTime_insert_largest A k hA]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [walkPinningPreviousMarkedTime_insert_of_le A k j (hA j hj).le]

/-- The finite uniform walk average factors across two disjoint increment intervals. -/
theorem average_walk_prefix_increment {d M R : ℕ} (hd : 0 < d)
    (F : WalkSteps d M → ℝ) (H : LatticeSite d → ℝ) :
    (∑ s : WalkSteps d (M + R), F (fun j => s (Fin.castAdd R j)) *
      H (walkPositionAt hd s (M + R) le_rfl - walkPositionAt hd s M (Nat.le_add_right M R))) /
        (2 * (d : ℝ)) ^ (M + R) =
      ((∑ a : WalkSteps d M, F a) / (2 * (d : ℝ)) ^ M) *
        ((∑ b : WalkSteps d R, H (walkPositionAt hd b R le_rfl)) / (2 * (d : ℝ)) ^ R) := by
  let e : WalkSteps d M × WalkSteps d R ≃ WalkSteps d (M + R) := Fin.appendEquiv M R
  have hs : (∑ s : WalkSteps d (M + R), F (fun j => s (Fin.castAdd R j)) *
      H (walkPositionAt hd s (M + R) le_rfl - walkPositionAt hd s M (Nat.le_add_right M R))) =
        (∑ a : WalkSteps d M, F a) * (∑ b : WalkSteps d R, H (walkPositionAt hd b R le_rfl)) := by
    calc
      _ = ∑ p : WalkSteps d M × WalkSteps d R,
          F (fun j => (e p) (Fin.castAdd R j)) *
            H (walkPositionAt hd (e p) (M + R) le_rfl - walkPositionAt hd (e p) M (Nat.le_add_right M R)) :=
        (e.sum_comp _).symm
      _ = ∑ a : WalkSteps d M, ∑ b : WalkSteps d R, F a * H (walkPositionAt hd b R le_rfl) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        change F (fun j => (Fin.append a b) (Fin.castAdd R j)) *
          H (walkPositionAt hd (Fin.append a b) (M + R) le_rfl -
            walkPositionAt hd (Fin.append a b) M (Nat.le_add_right M R)) = _
        rw [walkPositionAt_append_right hd a b R le_rfl,
          walkPositionAt_append_left hd a b M le_rfl, add_sub_cancel_left]
        simp only [Fin.append_left]
      _ = _ := by
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
  rw [hs, pow_add]
  exact (div_mul_div_comm _ _ _ _).symm

/-- Free increments after the queried interval do not change this factorization. -/
theorem average_walk_prefix_increment_le {d M K N : ℕ} (hd : 0 < d)
    (hMK : M ≤ K) (hKN : K ≤ N) (F : WalkSteps d M → ℝ) (H : LatticeSite d → ℝ) :
    (∑ s : WalkSteps d N, F (fun j => s (Fin.castLE (hMK.trans hKN) j)) *
      H (walkPositionAt hd s K hKN - walkPositionAt hd s M (hMK.trans hKN))) /
        (2 * (d : ℝ)) ^ N =
      ((∑ a : WalkSteps d M, F a) / (2 * (d : ℝ)) ^ M) *
        ((∑ b : WalkSteps d (K - M), H (walkPositionAt hd b (K - M) le_rfl)) /
          (2 * (d : ℝ)) ^ (K - M)) := by
  let G (v : WalkSteps d K) : ℝ := F (fun j => v (Fin.castLE hMK j)) *
    H (walkPositionAt hd v K le_rfl - walkPositionAt hd v M hMK)
  have he (s : WalkSteps d N) :
      F (fun j => s (Fin.castLE (hMK.trans hKN) j)) *
        H (walkPositionAt hd s K hKN - walkPositionAt hd s M (hMK.trans hKN)) =
      G (fun j => s (Fin.castLE hKN j)) := by
    dsimp only [G]
    rw [walkPositionAt_prefix hd hKN s K le_rfl, walkPositionAt_prefix hd hKN s M hMK]
    rfl
  calc
    _ = (∑ s : WalkSteps d N, G (fun j => s (Fin.castLE hKN j))) / (2 * (d : ℝ)) ^ N :=
      congrArg (fun x : ℝ => x / (2 * (d : ℝ)) ^ N) (Finset.sum_congr rfl (fun s _ => he s))
    _ = (∑ v : WalkSteps d K, G v) / (2 * (d : ℝ)) ^ K := average_walk_prefix_le hd hKN G
    _ = _ := by
      obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le hMK
      dsimp only [G]
      rw [Nat.add_sub_cancel_left]
      exact average_walk_prefix_increment (M := M) (R := R) hd F H

/-- The averaged transition weight is exactly the two-walk collision probability. -/
theorem average_transition_at_endpoint {d : ℕ} (hd : 0 < d) (N : ℕ) :
    (∑ s : WalkSteps d N, simpleWalkTransitionProbability hd N (walkPositionAt hd s N le_rfl)) /
        (2 * (d : ℝ)) ^ N = walkCollisionProbability hd N := by
  unfold walkCollisionProbability
  simp_rw [simpleWalkTransitionProbability]
  rw [← Finset.sum_div, div_div, two_mul N, pow_add, Finset.sum_comm]

/-- Averaging every selected transition interval produces its actual renewal probability. -/
theorem average_marked_weight_one {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    (∑ s : WalkSteps d N, walkPinningMarkedWeight hd hd3 1 s A) /
      (2 * (d : ℝ)) ^ N =
        renewalChainWeight (fun n => walkCollisionProbability hd n / (walkCollisionGreenFunction hd).toReal) A := by
  induction A using Finset.induction_on_max with
  | empty =>
    simp only [walkPinningMarkedWeight_empty, renewalChainWeight_empty, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, card_walkSteps]
    exact div_self (pow_ne_zero _ (by positivity))
  | insert k A hmax ih =>
    have hmax' : ∀ j ∈ A, j.val < k.val := fun j hj => hmax j hj
    let M := A.sup (fun j => j.val)
    have hMN : M ≤ N := Finset.sup_le (fun j _ => (Finset.mem_Icc.mp j.property).2)
    have hMk : M < k.val :=
      (Finset.sup_lt_iff (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)).2 hmax'
    have hkN : k.val ≤ N := (Finset.mem_Icc.mp k.property).2
    let q : ℝ := 1 / (walkCollisionGreenFunction hd).toReal
    let F (v : WalkSteps d M) : ℝ := ∏ j : A, q *
      simpleWalkTransitionProbability hd
        (j.val.val - (walkPinningPreviousMarkedTime A j.val).val)
        (walkPositionAt hd v j.val.val (Finset.le_sup (f := fun j => j.val) j.property) -
          walkPositionAt hd v (walkPinningPreviousMarkedTime A j.val).val
            ((walkPinningPreviousMarkedTime_lt A j.val).le.trans (Finset.le_sup (f := fun j => j.val) j.property)))
    have hw (u : WalkSteps d N) :
        walkPinningMarkedWeight hd hd3 1 u A = F (fun j => u (Fin.castLE hMN j)) := by
      unfold walkPinningMarkedWeight
      rw [← Finset.prod_coe_sort A]
      dsimp only [F]
      apply Finset.prod_congr rfl
      intro j _
      rw [walkPositionAt_prefix hd hMN u j.val.val,
        walkPositionAt_prefix hd hMN u (walkPinningPreviousMarkedTime A j.val).val]
    have hmean : (∑ v : WalkSteps d M, F v) / (2 * (d : ℝ)) ^ M =
        renewalChainWeight (fun n => walkCollisionProbability hd n / (walkCollisionGreenFunction hd).toReal) A := by
      calc
        _ = (∑ u : WalkSteps d N, F (fun j => u (Fin.castLE hMN j))) /
            (2 * (d : ℝ)) ^ N := (average_walk_prefix_le hd hMN F).symm
        _ = (∑ u : WalkSteps d N, walkPinningMarkedWeight hd hd3 1 u A) /
            (2 * (d : ℝ)) ^ N :=
          congrArg (fun x : ℝ => x / (2 * (d : ℝ)) ^ N)
            (Finset.sum_congr rfl (fun u _ => (hw u).symm))
        _ = _ := ih
    have hp : (walkPinningPreviousMarkedTime A k).val = M := by
      change (A.filter (fun j => j.val < k.val)).sup (fun j => j.val) = _
      rw [Finset.filter_eq_self.mpr hmax']
    have hpos (u : WalkSteps d N) :
        walkPositionAt hd u (walkPinningPreviousMarkedTime A k).val
          (Nat.le_of_lt_succ (walkPinningPreviousMarkedTime A k).isLt) =
        walkPositionAt hd u M hMN :=
      walkPositionAt_congr_time hd u _ _ hp
    have hpoint (u : WalkSteps d N) :
        walkPinningMarkedWeight hd hd3 1 u (insert k A) =
          q * (F (fun j => u (Fin.castLE hMN j)) *
            simpleWalkTransitionProbability hd (k.val - M)
              (walkPositionAt hd u k.val hkN - walkPositionAt hd u M hMN)) := by
      rw [walkPinningMarkedWeight_insert_largest hd hd3 1 u A k hmax', hpos, hp, hw]
      dsimp only [q]
      ring
    calc
      _ = q * ((∑ u : WalkSteps d N,
          F (fun j => u (Fin.castLE hMN j)) *
            simpleWalkTransitionProbability hd (k.val - M)
              (walkPositionAt hd u k.val hkN - walkPositionAt hd u M hMN)) /
            (2 * (d : ℝ)) ^ N) := by
        rw [Finset.sum_congr rfl (fun u _ => hpoint u), ← Finset.mul_sum, mul_div_assoc]
      _ = q * (((∑ v : WalkSteps d M, F v) / (2 * (d : ℝ)) ^ M) *
          ((∑ b : WalkSteps d (k.val - M), simpleWalkTransitionProbability hd (k.val - M)
            (walkPositionAt hd b (k.val - M) le_rfl)) / (2 * (d : ℝ)) ^ (k.val - M))) := by
        rw [average_walk_prefix_increment_le hd hMk.le hkN F]
      _ = _ := by
        rw [average_transition_at_endpoint, hmean, renewalChainWeight_insert_largest _ A k hmax']
        dsimp only [q, M]
        ring

theorem walk_pinning_coarse_partition_annealed_identity : (
∀ (d : ℕ) (hd : 0 < d) (hd3 : 3 ≤ d) (N : ℕ) (L : ℕ+) (I : Finset ℕ+),
  (∑ s : WalkSteps d N, walkPinningCoarsePartitionFunction hd hd3 1 L s I) /
    (2 * (d : ℝ)) ^ N = walkPinningRenewalBlockProbability hd hd3 N L I
) := by
  intro d hd hd3 N L I
  unfold walkPinningCoarsePartitionFunction walkPinningRenewalBlockProbability
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : A.sup (fun k => k.val) = N ∧ walkPinningVisitedBlocks L A = I
  · simp only [h]
    exact average_marked_weight_one hd hd3 A
  · simp only [h, ite_false, Finset.sum_const_zero, zero_div]

end
end LeanPractice.PathOverlap.Providers
