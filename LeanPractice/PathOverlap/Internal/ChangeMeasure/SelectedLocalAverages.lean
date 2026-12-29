module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.SelectedPatternAveraging
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.ChangeProduct
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.LocalPatternAverage
import Mathlib.Tactic

/-! Sum all local conditional patterns and average the original full path.
The result is a product of the actual renewal masses and conditional means. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem average_selected_local_pattern_sums {d m : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (L : ℕ+) (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (I : Finset ℕ+) (hI : ∀ j ∈ I, j.val ≤ m)
    (a b : I → Fin (L.val + 1)) (hab : ∀ j, a j ≤ b j) :
    let C := fun j : I => {A : Finset ↥(Finset.Icc (1 : ℕ) L.val) //
      (∀ k ∈ A, (a j).val < k.val ∧ k.val ≤ (b j).val) ∧
        max (a j).val (A.sup (fun k => k.val)) = (b j).val}
    let o := fun j : I => (j.val.val - 1) * L.val
    let T := fun (s : WalkSteps d (m * L.val)) (j : I) (A : C j) =>
      ∏ k ∈ A.val, simpleWalkTransitionProbability hd
        ((o j + k.val) - (o j + (max (a j) (walkPinningPreviousMarkedTime A.val k)).val))
        (walkPositionAt hd s (o j + k.val) (by
            have hb := block_end_le_of_label_le L j.val (hI j.val j.property)
            change o j + L.val ≤ m * L.val at hb
            have hk := (Finset.mem_Icc.mp k.property).2
            omega) -
          walkPositionAt hd s (o j + (max (a j) (walkPinningPreviousMarkedTime A.val k)).val)
            (by
              have hb := block_end_le_of_label_le L j.val (hI j.val j.property)
              change o j + L.val ≤ m * L.val at hb
              have hp := (max (a j) (walkPinningPreviousMarkedTime A.val k)).isLt
              omega)) / (walkCollisionGreenFunction hd).toReal
    (∑ s : WalkSteps d (m * L.val),
      walkPinningChangeWeight hd L K γ hγ hγ1 s I
        (fun j hj => Nat.mul_le_mul_right L.val (hI j hj)) *
        ∑ A : (j : I) → C j, ∏ j : I, T s j (A j)) / (2 * (d : ℝ)) ^ (m * L.val) =
      ∏ j : I, DirectedPolymer.renewalMassFunction
        (fun _ g => walkCollisionProbability hd ((g.val - 1) + 1) /
          (walkCollisionGreenFunction hd).toReal) 0 ((b j).val - (a j).val) (Nat.zero_le _) *
        walkPinningConditionalRenewalExpectation hd hd3 (a j) (b j) (hab j)
          (fun A hA => walkPinningTiltedExpectation hd (a j) A hA
            (fun u => walkPinningChangeWeight hd L K γ hγ hγ1 u {1}
              (by intro k hk; have hk1 := Finset.mem_singleton.mp hk; subst k; simp))) := by
  intro C o T
  let G (s : WalkSteps d (m * L.val)) (j : I) (A : C j) : ℝ :=
    walkPinningChangeWeight hd L K γ hγ hγ1 s {j.val}
      (by intro k hk; have hk1 := Finset.mem_singleton.mp hk; subst k
          exact Nat.mul_le_mul_right L.val (hI j.val j.property)) * T s j A
  let H (j : I) (A : C j) (u : WalkSteps d L.val) : ℝ :=
    walkPinningChangeWeight hd L K γ hγ hγ1 u {1}
      (by intro k hk; have hk1 := Finset.mem_singleton.mp hk; subst k; simp) *
      ∏ k ∈ A.val, simpleWalkTransitionProbability hd
        (k.val - (max (a j) (walkPinningPreviousMarkedTime A.val k)).val)
        (walkPositionAt hd u k.val (Finset.mem_Icc.mp k.property).2 -
          walkPositionAt hd u (max (a j) (walkPinningPreviousMarkedTime A.val k)).val
            (Nat.le_of_lt_succ (max (a j) (walkPinningPreviousMarkedTime A.val k)).isLt)) /
              (walkCollisionGreenFunction hd).toReal
  let φ (j : I) (A : C j) : ℝ := (∑ u : WalkSteps d L.val, H j A u) / (2 * (d : ℝ)) ^ L.val
  have hpoint (s : WalkSteps d (m * L.val)) :
      walkPinningChangeWeight hd L K γ hγ hγ1 s I
        (fun j hj => Nat.mul_le_mul_right L.val (hI j hj)) *
        (∑ A : (j : I) → C j, ∏ j : I, T s j (A j)) =
      ∑ A : (j : I) → C j, ∏ j : I, G s j (A j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A _
    dsimp only [G]
    rw [Finset.prod_mul_distrib, change_weight_eq_product_singletons]
  have hfixed (A : (j : I) → C j) :
      (∑ s : WalkSteps d (m * L.val), ∏ j : I, G s j (A j)) /
        (2 * (d : ℝ)) ^ (m * L.val) = ∏ j : I, φ j (A j) :=
    average_selected_physical_block_pattern_product hd L K γ hγ hγ1 I hI a
      (fun j => (A j).val) (fun j k hk => ((A j).property.1 k hk).1)
  calc
    _ = ∑ A : (j : I) → C j,
        (∑ s : WalkSteps d (m * L.val), ∏ j : I, G s j (A j)) /
          (2 * (d : ℝ)) ^ (m * L.val) := by
      simp_rw [hpoint]
      rw [Finset.sum_comm, Finset.sum_div]
    _ = ∑ A : (j : I) → C j, ∏ j : I, φ j (A j) :=
      Finset.sum_congr rfl (fun A _ => hfixed A)
    _ = ∏ j : I, ∑ A : C j, φ j A := (Fintype.prod_sum φ).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      dsimp only [φ, H]
      rw [← Finset.sum_div, Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact average_local_pattern_sum_eq_conditional hd hd3 (a j) (b j) (hab j)
        (fun u => walkPinningChangeWeight hd L K γ hγ hγ1 u {1}
          (by intro k hk; have hk1 := Finset.mem_singleton.mp hk; subst k; simp))

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
