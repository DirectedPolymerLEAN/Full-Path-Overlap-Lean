module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Log-convex positive-gap tails with a defect

Finite Cauchy--Schwarz is applied before passing to summable tails. The extra
constant is the missing mass of a subprobability kernel in the later application.
-/

open Filter
open scoped BigOperators Topology
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- Adding a nonnegative constant to each of three finite sums preserves their
Cauchy--Schwarz comparison. -/
theorem add_constant_sq_le_sum_mul_sum {ι : Type*} (S : Finset ι)
    (a b c : ι → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hc : ∀ i ∈ S, 0 ≤ c i)
    (habc : ∀ i ∈ S, (b i) ^ 2 ≤ a i * c i) :
    (δ + ∑ i ∈ S, b i) ^ 2 ≤
      (δ + ∑ i ∈ S, a i) * (δ + ∑ i ∈ S, c i) := by
  have hsq := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S ha hc habc
  have hA := Finset.sum_nonneg ha
  have hC := Finset.sum_nonneg hc
  have hmean := two_mul_le_add_of_sq_le_mul hA hC hsq
  have hprod := mul_nonneg hδ (sub_nonneg.mpr hmean)
  nlinarith only [hsq, hprod]

/-- A summable nonnegative log-convex sequence has log-convex tails even when a
fixed nonnegative defect is added to every tail. -/
theorem tails_with_defect_log_convex (q : ℕ → ℝ) (δ : ℝ)
    (hq : ∀ n, 0 ≤ q n) (hqs : Summable q) (hδ : 0 ≤ δ)
    (hlog : ∀ n, q (n + 1) ^ 2 ≤ q n * q (n + 2)) :
    ∀ n : ℕ,
      (δ + ∑' j : ℕ, q (n + 1 + j)) ^ 2 ≤
        (δ + ∑' j : ℕ, q (n + j)) *
          (δ + ∑' j : ℕ, q (n + 2 + j)) := by
  have hshift (k : ℕ) : Summable (fun j : ℕ => q (k + j)) :=
    ((summable_nat_add_iff k).mpr hqs).congr
      (fun j => congrArg q (Nat.add_comm j k))
  have hlim (k : ℕ) :
      Tendsto (fun M : ℕ => δ + ∑ j ∈ Finset.range M, q (k + j)) atTop
        (𝓝 (δ + ∑' j : ℕ, q (k + j))) :=
    tendsto_const_nhds.add (hshift k).tendsto_sum_tsum_nat
  intro n
  apply le_of_tendsto_of_tendsto ((hlim (n + 1)).pow 2)
    ((hlim n).mul (hlim (n + 2)))
  apply Filter.Eventually.of_forall
  intro M
  apply add_constant_sq_le_sum_mul_sum (Finset.range M)
    (fun j => q (n + j)) (fun j => q (n + 1 + j)) (fun j => q (n + 2 + j))
    δ hδ (fun j _ => hq (n + j)) (fun j _ => hq (n + 2 + j))
  intro j _
  rw [show n + 1 + j = n + j + 1 by omega,
    show n + 2 + j = n + j + 2 by omega]
  exact hlog (n + j)

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
