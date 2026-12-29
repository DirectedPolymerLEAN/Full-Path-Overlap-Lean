module

public import LeanPractice.PathOverlap.WalkPinningCoarseGraining
public import LeanPractice.PathOverlap.WalkPinningTwoStepTiltLaws
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltEvenStartReturnProbability
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltOddStartReturnProbability
import LeanPractice.PathOverlap.Internal.PathConcatenation
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal
public section

theorem twoStepTiltExpectation_mul_left {d N : ℕ} (hd : 0 < d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (c : ℝ) (F : WalkSteps d N → ℝ) :
    walkPinningTwoStepTiltExpectation hd t ht0 htd (fun s => c * F s) =
      c * walkPinningTwoStepTiltExpectation hd t ht0 htd F := by
  unfold walkPinningTwoStepTiltExpectation
  simp_rw [mul_left_comm (walkPinningTwoStepTiltDensity hd t ht0 htd _) c]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem marked_gap_product_insert_largest {N : ℕ} (Q : ℕ → ℕ → ℝ)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (k : ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ j ∈ A, j.val < k.val) :
    (∏ j ∈ insert k A, Q (walkPinningPreviousMarkedTime (insert k A) j).val j.val) =
      Q (A.sup (fun j => j.val)) k.val *
        ∏ j ∈ A, Q (walkPinningPreviousMarkedTime A j).val j.val := by
  have hk : k ∉ A := fun hk => (lt_irrefl k.val) (hA k hk)
  rw [Finset.prod_insert hk, walkPinningPreviousMarkedTime_insert_largest A k hA]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [walkPinningPreviousMarkedTime_insert_of_le A k j (hA j hj).le]

/-- Combinatorial assembly. Its two explicit inputs must be supplied by the
actual prefix and last-gap proofs; this lemma alone does not prove their factorization. -/
theorem twoStepTiltExpectation_markedWeight_of_prefix_transition {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (hprefix : ∀ {M N : ℕ} (hMN : M ≤ N) (F : WalkSteps d M → ℝ),
      walkPinningTwoStepTiltExpectation hd t ht0 htd
        (fun s : WalkSteps d N => F (fun j => s (Fin.castLE hMN j))) =
      walkPinningTwoStepTiltExpectation hd t ht0 htd F)
    (gap : ∀ {M K N : ℕ} (hMK : M < K) (hKN : K ≤ N) (F : WalkSteps d M → ℝ),
      walkPinningTwoStepTiltExpectation hd t ht0 htd
        (fun s : WalkSteps d N =>
          F (fun j => s (Fin.castLE (hMK.le.trans hKN) j)) *
            simpleWalkTransitionProbability hd (K - M)
              (walkPositionAt hd s K hKN - walkPositionAt hd s M (hMK.le.trans hKN))) =
      walkPinningTwoStepTiltExpectation hd t ht0 htd F *
        (if Even M then walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (K - M)
        else walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (K - M)))
    (z : ℝ) (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    walkPinningTwoStepTiltExpectation hd t ht0 htd
      (fun s : WalkSteps d N => walkPinningMarkedWeight hd hd3 z s A) =
      ∏ k ∈ A,
        (z / (walkCollisionGreenFunction hd).toReal) *
          (if Even (walkPinningPreviousMarkedTime A k).val then
            walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd
              (k.val - (walkPinningPreviousMarkedTime A k).val)
          else walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd
              (k.val - (walkPinningPreviousMarkedTime A k).val)) := by
  let Q (i j : ℕ) : ℝ := (z / (walkCollisionGreenFunction hd).toReal) *
    (if Even i then walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (j - i)
    else walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (j - i))
  change _ = ∏ k ∈ A, Q (walkPinningPreviousMarkedTime A k).val k.val
  induction A using Finset.induction_on_max with
  | empty =>
    simp only [walkPinningMarkedWeight_empty, Finset.prod_empty]
    exact twoStepTiltExpectation_one hd t ht0 htd
  | insert k A hmax ih =>
    have hmax' : ∀ j ∈ A, j.val < k.val := fun j hj => hmax j hj
    let M := A.sup (fun j => j.val)
    have hMN : M ≤ N := Finset.sup_le (fun j _ => (Finset.mem_Icc.mp j.property).2)
    have hMk : M < k.val :=
      (Finset.sup_lt_iff (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)).2 hmax'
    have hkN : k.val ≤ N := (Finset.mem_Icc.mp k.property).2
    let q : ℝ := z / (walkCollisionGreenFunction hd).toReal
    let F (v : WalkSteps d M) : ℝ := ∏ j : A, q *
      simpleWalkTransitionProbability hd
        (j.val.val - (walkPinningPreviousMarkedTime A j.val).val)
        (walkPositionAt hd v j.val.val (Finset.le_sup (f := fun j => j.val) j.property) -
          walkPositionAt hd v (walkPinningPreviousMarkedTime A j.val).val
            ((walkPinningPreviousMarkedTime_lt A j.val).le.trans (Finset.le_sup (f := fun j => j.val) j.property)))
    have hw (u : WalkSteps d N) :
        walkPinningMarkedWeight hd hd3 z u A = F (fun j => u (Fin.castLE hMN j)) := by
      unfold walkPinningMarkedWeight
      rw [← Finset.prod_coe_sort A]
      dsimp only [F]
      apply Finset.prod_congr rfl
      intro j _
      rw [walkPositionAt_prefix hd hMN u j.val.val,
        walkPositionAt_prefix hd hMN u (walkPinningPreviousMarkedTime A j.val).val]
    have hmean : walkPinningTwoStepTiltExpectation hd t ht0 htd F =
        ∏ j ∈ A, Q (walkPinningPreviousMarkedTime A j).val j.val := by
      calc
        _ = walkPinningTwoStepTiltExpectation hd t ht0 htd
            (fun u : WalkSteps d N => F (fun j => u (Fin.castLE hMN j))) := (hprefix hMN F).symm
        _ = walkPinningTwoStepTiltExpectation hd t ht0 htd
            (fun u : WalkSteps d N => walkPinningMarkedWeight hd hd3 z u A) := by
          congr 1
          funext u
          exact (hw u).symm
        _ = _ := ih
    have hp : (walkPinningPreviousMarkedTime A k).val = M := by
      change (A.filter (fun j => j.val < k.val)).sup (fun j => j.val) = _
      rw [Finset.filter_eq_self.mpr hmax']
    have hpos (u : WalkSteps d N) :
        walkPositionAt hd u (walkPinningPreviousMarkedTime A k).val
          (Nat.le_of_lt_succ (walkPinningPreviousMarkedTime A k).isLt) =
        walkPositionAt hd u M hMN := walkPositionAt_congr_time hd u _ _ hp
    have hpoint (u : WalkSteps d N) :
        walkPinningMarkedWeight hd hd3 z u (insert k A) =
          q * (F (fun j => u (Fin.castLE hMN j)) *
            simpleWalkTransitionProbability hd (k.val - M)
              (walkPositionAt hd u k.val hkN - walkPositionAt hd u M hMN)) := by
      rw [walkPinningMarkedWeight_insert_largest hd hd3 z u A k hmax', hpos, hp, hw]
      dsimp only [q]
      ring
    calc
      _ = walkPinningTwoStepTiltExpectation hd t ht0 htd
          (fun u : WalkSteps d N => q * (F (fun j => u (Fin.castLE hMN j)) *
            simpleWalkTransitionProbability hd (k.val - M)
              (walkPositionAt hd u k.val hkN - walkPositionAt hd u M hMN))) := by
        congr 1
        funext u
        exact hpoint u
      _ = q * walkPinningTwoStepTiltExpectation hd t ht0 htd
          (fun u : WalkSteps d N => F (fun j => u (Fin.castLE hMN j)) *
            simpleWalkTransitionProbability hd (k.val - M)
              (walkPositionAt hd u k.val hkN - walkPositionAt hd u M hMN)) :=
        twoStepTiltExpectation_mul_left hd t ht0 htd q _
      _ = q * (walkPinningTwoStepTiltExpectation hd t ht0 htd F *
          (if Even M then walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (k.val - M)
          else walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (k.val - M))) := by
        rw [gap hMk hkN F]
      _ = _ := by
        rw [hmean, marked_gap_product_insert_largest Q A k hmax']
        dsimp only [Q, q, M]
        ring

end
end LeanPractice.PathOverlap.Internal
