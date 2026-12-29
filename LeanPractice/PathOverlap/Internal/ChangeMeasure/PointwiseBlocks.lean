module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.PointwiseBlock
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.OrderedChains
import Mathlib.Tactic

/-! Pointwise reduction over an ordered family of visited blocks. Crossing
factors are removed here, before any environment average or independence step. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
public section

theorem ordered_blocks_pointwise_reduction {ι : Type*} [LinearOrder ι]
    (w : ℕ → ℕ → ℝ) (hw : ∀ i j, 0 ≤ w i j) (K : ℕ → ℝ) (C : ℝ)
    (hcross : ∀ p a : ℕ, p < a → w p a ≤ C * K (a - p))
    (L : ℕ+) (I : Finset ι) (A : ι → Finset ℕ) (hne : ∀ j, (A j).Nonempty)
    (hcard : ∀ j ∈ I, (A j).card ≤ L.val)
    (hpos : ∀ j ∈ I, ∀ x ∈ A j, 0 < x)
    (horder : ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y) :
    finiteChainWeight (fun i j => (1 + 1 / (L : ℝ)) * w i j) 0 (I.biUnion A) ≤
      (C * Real.exp 1) ^ I.card *
        ∏ j ∈ I,
          K ((A j).min' (hne j) - (((I.filter (fun i => i < j)).biUnion A).sup id)) *
            finiteChainWeight w ((A j).min' (hne j)) ((A j).erase ((A j).min' (hne j))) := by
  let pred (j : ι) := ((I.filter (fun i => i < j)).biUnion A).sup id
  let first (j : ι) := (A j).min' (hne j)
  have hgap (j : ι) (hj : j ∈ I) : pred j < first j := by
    apply (Finset.sup_lt_iff (hpos j hj (first j) ((A j).min'_mem (hne j)))).mpr
    intro x hx
    obtain ⟨i, hi, hxA⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hiI, hij⟩ := Finset.mem_filter.mp hi
    exact horder i hiI j hj hij x hxA (first j) ((A j).min'_mem (hne j))
  rw [finiteChainWeight_ordered_blocks _ 0 I A horder]
  simp only [Nat.zero_max]
  change (∏ j ∈ I, finiteChainWeight (fun i j => (1 + 1 / (L : ℝ)) * w i j)
      (pred j) (A j)) ≤
    (C * Real.exp 1) ^ I.card * ∏ j ∈ I,
      K (first j - pred j) * finiteChainWeight w (first j) ((A j).erase (first j))
  calc
    _ ≤ ∏ j ∈ I, (C * Real.exp 1) *
        (K (first j - pred j) * finiteChainWeight w (first j) ((A j).erase (first j))) := by
      apply Finset.prod_le_prod₀
      · intro j _
        apply finiteChainWeight_nonneg_of_nonneg
        intro i k
        exact mul_nonneg (by positivity) (hw i k)
      · intro j hj
        have h := block_chain_pointwise_reduction w hw C (K (first j - pred j)) L
          (pred j) (A j) (hne j) (hcard j hj) (hgap j hj).le
          (hcross (pred j) (first j) (hgap j hj))
        exact h.trans_eq (by ring)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
