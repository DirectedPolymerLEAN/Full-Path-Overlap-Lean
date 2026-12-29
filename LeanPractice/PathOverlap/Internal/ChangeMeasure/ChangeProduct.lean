module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.BlockTranslation

/-! The actual change weight is the product of the same first-block change
weight on exactly the selected physical blocks, with one common epsilon. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem change_weight_eq_product_extracted_blocks {d N : ℕ} (hd : 0 < d)
    (L : ℕ+) (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (s : WalkSteps d N) (I : Finset ℕ+)
    (hI : ∀ k ∈ I, k.val * L.val ≤ N) :
    walkPinningChangeWeight hd L K γ hγ hγ1 s I hI =
      ∏ j : I, walkPinningChangeWeight hd L K γ hγ hγ1
        (fun k : Fin L.val => s ⟨(j.val.val - 1) * L.val + k.val,
          step_index_in_complete_block L j.val (hI j.val j.property) k⟩) {1}
        (by intro k hk; have hk1 := Finset.mem_singleton.mp hk; subst k; simp) := by
  unfold walkPinningChangeWeight
  apply Finset.prod_congr rfl
  intro j _
  simp only [Fintype.prod_unique]
  change (if K < walkPinningBlockQuadraticForm hd L s j.val (hI j.val j.property)
    then walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1) = _
  rw [walkPinningBlockQuadraticForm_eq_first_block hd L s j.val (hI j.val j.property)]
  have hdflt : (default : ↥({1} : Finset ℕ+)).val = 1 :=
    Finset.mem_singleton.mp (default : ↥({1} : Finset ℕ+)).property
  simp only [hdflt]

theorem change_weight_eq_product_singletons {d N : ℕ} (hd : 0 < d)
    (L : ℕ+) (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (s : WalkSteps d N) (I : Finset ℕ+)
    (hI : ∀ k ∈ I, k.val * L.val ≤ N) :
    walkPinningChangeWeight hd L K γ hγ hγ1 s I hI =
      ∏ j : I, walkPinningChangeWeight hd L K γ hγ hγ1 s {j.val}
        (by intro k hk; have hk1 := Finset.mem_singleton.mp hk; subst k; exact hI j.val j.property) := by
  rw [change_weight_eq_product_extracted_blocks hd L K γ hγ hγ1 s I hI]
  apply Finset.prod_congr rfl
  intro j _
  exact (change_weight_singleton_eq_first_block hd L K γ hγ hγ1 s j.val
    (hI j.val j.property)).symm

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
