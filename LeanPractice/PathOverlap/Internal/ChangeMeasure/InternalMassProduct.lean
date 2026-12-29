module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.GapMass
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Only strict internal marks are summed here. Every endpoint-dependent
incoming factor remains present in the resulting joint endpoint weight. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
public section

theorem sum_internal_products_eq_mass_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℕ → ℝ) (a b : ι → ℕ) (hab : ∀ i, a i ≤ b i) (c : ι → ℝ) :
    (∑ B : (i : ι) → ↥((Finset.Ioo (a i) (b i)).powerset),
      ∏ i, c i *
        (if a i = b i then 1 else
          finiteChainWeight (fun k l => K (l - k)) (a i) (insert (b i) (B i).val))) =
      ∏ i, c i * DirectedPolymer.renewalMassFunction (fun _ g => K g.val)
        0 (b i - a i) (Nat.zero_le _) := by
  let H (i : ι) (B : ↥((Finset.Ioo (a i) (b i)).powerset)) : ℝ :=
    c i * (if a i = b i then 1 else
      finiteChainWeight (fun k l => K (l - k)) (a i) (insert (b i) B.val))
  change (∑ B : (i : ι) → ↥((Finset.Ioo (a i) (b i)).powerset), ∏ i, H i (B i)) = _
  rw [← Fintype.prod_sum H]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [H]
  rw [← Finset.mul_sum]
  apply congrArg (fun t : ℝ => c i * t)
  calc
    _ = ∑ B ∈ (Finset.Ioo (a i) (b i)).powerset,
        if a i = b i then 1 else
          finiteChainWeight (fun k l => K (l - k)) (a i) (insert (b i) B) :=
      Finset.sum_coe_sort _ _
    _ = _ := internal_gap_chain_sum_eq_mass K (a i) (b i) (hab i)

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
