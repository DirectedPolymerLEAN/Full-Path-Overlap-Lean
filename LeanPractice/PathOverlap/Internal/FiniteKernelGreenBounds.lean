module

public import LeanPractice.PathOverlap.Internal.FiniteKernelGreenSeries
import Mathlib.Tactic

open scoped BigOperators Topology
open Filter
namespace LeanPractice.PathOverlap.Internal
public section
variable {G : Type*} [AddCommGroup G]

theorem green_regularization_factor_lower (r t η b : ℝ)
    (hr : (1 / 2 : ℝ) ≤ r) (hr1 : r ≤ 1)
    (ht : 0 ≤ t) (hη : 0 ≤ η) (hb : 0 ≤ b) :
    (t * η / 2) * b ≤ (r * t) * (1 - r + 2 * r * η) * b := by
  have hr0 : 0 ≤ r := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hr
  have hC : η ≤ 1 - r + 2 * r * η := by
    have h1 : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    have h2 : 0 ≤ (2 * r - 1) * η := mul_nonneg (by linarith only [hr]) hη
    nlinarith only [h1, h2]
  have hrt : t / 2 ≤ r * t := by nlinarith only [hr, ht]
  have hprod : t * η / 2 ≤ (r * t) * (1 - r + 2 * r * η) := by
    calc
      t * η / 2 = (t / 2) * η := by ring
      _ ≤ (r * t) * η := mul_le_mul_of_nonneg_right hrt hη
      _ ≤ (r * t) * (1 - r + 2 * r * η) :=
        mul_le_mul_of_nonneg_left hC (mul_nonneg hr0 ht)
  exact mul_le_mul_of_nonneg_right hprod hb

theorem finiteKernel_green_deficit {ι : Type*} (s : Finset ι)
    (f : ι → FiniteKernel G) (F μ H B : FiniteKernel G)
    (hμ : ∀ x, 0 ≤ μ.coeff x) (hmμ : kernelMass μ = 1) (hμs : kernelReflect μ = μ)
    (hH : ∀ x, 0 ≤ H.coeff x) (hmH : kernelMass H = 1) (hHs : kernelReflect H = H)
    (t η : ℝ) (ht : 0 ≤ t) (hη0 : 0 ≤ η) (hη : η ≤ H.coeff 0)
    (hPQ : μ ^ 4 - H = t • B) (hFB : F * B = ∑ i ∈ s, f i * kernelReflect (f i))
    (hSP : Summable (fun n : ℕ => (F * (μ ^ 4) ^ n).coeff 0))
    (hSH : Summable (fun n : ℕ => (F * H ^ n).coeff 0)) :
    (t * η / 2) * (F * B).coeff 0 ≤
      (∑' n : ℕ, (F * (μ ^ 4) ^ n).coeff 0) - (∑' n : ℕ, (F * H ^ n).coeff 0) := by
  classical
  obtain ⟨r, hr, hlim⟩ := exists_green_regularization_sequence
  have hr0 (n : ℕ) : 0 ≤ r n := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hr n).1
  have hr1 (n : ℕ) : r n ≤ 1 := (hr n).2.le
  have hFB0 : 0 ≤ (F * B).coeff 0 := by
    rw [hFB, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun i _ => kernel_square_coeff_zero_nonneg (f i)
  have hl (n : ℕ) : (t * η / 2) * (F * B).coeff 0 ≤
      (∑' k : ℕ, r n ^ k * (F * (μ ^ 4) ^ k).coeff 0) -
        (∑' k : ℕ, r n ^ k * (F * H ^ k).coeff 0) := by
    exact (green_regularization_factor_lower (r n) t η ((F * B).coeff 0)
      (hr n).1 (hr1 n) ht hη0 hFB0).trans
      (finiteKernel_regularized_deficit s f F μ H B hμ hmμ hμs hH hmH hHs
        (r n) t η (hr0 n) (hr n).2 ht hη hPQ hFB)
  have hLP := tendsto_regularized_real_tsum r hr0 hr1 hlim
    (fun k : ℕ => (F * (μ ^ 4) ^ k).coeff 0) hSP
  have hLH := tendsto_regularized_real_tsum r hr0 hr1 hlim
    (fun k : ℕ => (F * H ^ k).coeff 0) hSH
  exact ge_of_tendsto (hLP.sub hLH) (Eventually.of_forall hl)

theorem finiteKernel_green_strict_order {ι : Type*} (s : Finset ι)
    (f : ι → FiniteKernel G) (C U H B : FiniteKernel G)
    (hU : ∀ x, 0 ≤ U.coeff x)
    (hH : ∀ x, 0 ≤ H.coeff x) (hmH : kernelMass H = 1) (hHs : kernelReflect H = H)
    (t η : ℝ) (ht : 0 < t) (hη0 : 0 < η) (hη : η ≤ H.coeff 0)
    (hUH : U - H = t • B) (hB : B = ∑ i ∈ s, f i * kernelReflect (f i))
    (hB0 : 0 < B.coeff 0)
    (hOdd : Summable (fun n : ℕ => ((C + U) * H ^ n).coeff 0))
    (hEven : Summable (fun n : ℕ => ((1 + C) * H ^ n).coeff 0)) :
    (∑' n : ℕ, ((1 + C) * H ^ n).coeff 0) - 1 <
      (∑' n : ℕ, ((C + U) * H ^ n).coeff 0) := by
  classical
  obtain ⟨r, hr, hlim⟩ := exists_green_regularization_sequence
  have hr0 (n : ℕ) : 0 ≤ r n := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hr n).1
  have hr1 (n : ℕ) : r n ≤ 1 := (hr n).2.le
  have hl (n : ℕ) : (t * η / 2) * B.coeff 0 ≤
      (∑' k : ℕ, r n ^ k * ((C + U) * H ^ k).coeff 0) -
        ((∑' k : ℕ, r n ^ k * ((1 + C) * H ^ k).coeff 0) - 1) := by
    rw [finiteKernel_regularized_green_order_identity C U H B hH hmH
      (r n) t (hr0 n) (hr n).2 hUH]
    have hSU : 0 ≤ ∑' k : ℕ, r n ^ k * (U * H ^ k).coeff 0 := by
      apply tsum_nonneg
      intro k
      exact mul_nonneg (pow_nonneg (hr0 n) k)
        (finiteKernel_mul_nonneg U (H ^ k) hU (finiteKernel_pow_nonneg H hH k) 0)
    have hSB := finiteKernel_squares_regularized_lower s f H hH hmH hHs
      (r n) η (hr0 n) (hr n).2 hη
    rw [← hB] at hSB
    calc
      (t * η / 2) * B.coeff 0 ≤ (r n * t) * (1 - r n + 2 * r n * η) * B.coeff 0 :=
        green_regularization_factor_lower (r n) t η (B.coeff 0)
          (hr n).1 (hr1 n) ht.le hη0.le hB0.le
      _ ≤ (r n * t) * (∑' k : ℕ, r n ^ k * (B * H ^ k).coeff 0) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hSB (mul_nonneg (hr0 n) ht.le)
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (hr1 n)) hSU)
  have hLO := tendsto_regularized_real_tsum r hr0 hr1 hlim
    (fun k : ℕ => ((C + U) * H ^ k).coeff 0) hOdd
  have hLE := tendsto_regularized_real_tsum r hr0 hr1 hlim
    (fun k : ℕ => ((1 + C) * H ^ k).coeff 0) hEven
  have hgap := ge_of_tendsto (hLO.sub (hLE.sub_const 1)) (Eventually.of_forall hl)
  have hc : 0 < (t * η / 2) * B.coeff 0 := by positivity
  exact sub_pos.mp (hc.trans_le hgap)

end
end LeanPractice.PathOverlap.Internal
