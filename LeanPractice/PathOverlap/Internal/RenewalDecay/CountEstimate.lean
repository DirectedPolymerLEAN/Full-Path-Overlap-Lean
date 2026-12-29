module

public import LeanPractice.PathOverlap.Internal.RenewalDecay.PartialSums
public import LeanPractice.PathOverlap.Internal.RenewalComparison.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! The small-count bound for the actual finite-product renewal expectation. -/

open scoped BigOperators Classical ENNReal
open MeasureTheory
open LeanPractice.PathOverlap.Internal.RenewalComparison

namespace LeanPractice.PathOverlap.Internal.RenewalDecay
public section

theorem gap_partial_sum_le_prefix {N : ℕ} (r : Fin N → ℕ+)
    (k : Fin N) (m : ℕ) (hkm : k.val < m) :
    finite_gap_partial_sum r k ≤ gapPrefixSum r m := by
  unfold finite_gap_partial_sum gapPrefixSum
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j.val ≤ k.val
  · have hjm : j.val < m := lt_of_le_of_lt hj hkm
    simp only [hj, hjm, ite_true, le_refl]
  · simp only [hj, ite_false]
    exact Nat.zero_le _

theorem count_ge_of_prefix_le {N : ℕ} (r : Fin N → ℕ+)
    (m h : ℕ) (hm : m ≤ N) (hs : gapPrefixSum r m ≤ h) :
    m ≤ finite_gap_count r h := by
  let f : Fin m → Fin N := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext (congrArg (fun k : Fin N => k.val) hij)
  change m ≤ (Finset.univ.filter (fun k : Fin N => finite_gap_partial_sum r k ≤ h)).card
  calc
    m = (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := by
      apply Finset.card_le_card
      intro k hk
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      exact (gap_partial_sum_le_prefix r (f j) m j.isLt).trans hs

theorem count_penalty_pointwise_bound {N : ℕ} (r : Fin N → ℕ+)
    (m : ℕ) (hm : m ≤ N) (hN : 0 < N)
    (a q : ℝ) (ha : 0 ≤ a) (hq : 0 < q) :
    Real.exp (-a * (finite_gap_count r N : ℝ)) ≤
      (N : ℝ) ^ (-q) * (gapPrefixSum r m : ℝ) ^ q +
        Real.exp (-a * (m : ℝ)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hprod : 0 ≤ (N : ℝ) ^ (-q) * (gapPrefixSum r m : ℝ) ^ q :=
    mul_nonneg (Real.rpow_nonneg hNr.le _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  by_cases hs : gapPrefixSum r m ≤ N
  · have hc : (m : ℝ) ≤ (finite_gap_count r N : ℝ) :=
      Nat.cast_le.mpr (count_ge_of_prefix_le r m N hm hs)
    calc
      _ ≤ Real.exp (-a * (m : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hc (neg_nonpos.mpr ha))
      _ ≤ _ := by linarith only [hprod]
  · have hNs : (N : ℝ) ≤ (gapPrefixSum r m : ℝ) := by
      exact_mod_cast (not_le.mp hs).le
    have hone : (1 : ℝ) ≤ (N : ℝ) ^ (-q) * (gapPrefixSum r m : ℝ) ^ q := by
      calc
        1 = (N : ℝ) ^ (-q) * (N : ℝ) ^ q := by
          rw [← Real.rpow_add hNr, neg_add_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hNr.le hNs hq.le) (Real.rpow_nonneg hNr.le _)
    have he : Real.exp (-a * (finite_gap_count r N : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (Nat.cast_nonneg _))
    exact he.trans (hone.trans (le_add_of_nonneg_right (Real.exp_pos _).le))

theorem renewal_count_transform_le_gap_moment (K : PMF ℕ+)
    (a q : ℝ) (ha : 0 ≤ a) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (N m : ℕ) (hN : 0 < N) (hm : m ≤ N) :
    letI : MeasurableSpace ℕ+ := ⊤
    Integrable (fun n : ℕ+ => (n : ℝ) ^ q) K.toMeasure →
      renewalCountLaplaceTransform K a N ≤
        (m : ℝ) * (∫ n : ℕ+, (n : ℝ) ^ q ∂K.toMeasure) *
          (N : ℝ) ^ (-q) + Real.exp (-a * (m : ℝ)) := by
  let : MeasurableSpace ℕ+ := ⊤
  intro hi
  let μ := Measure.pi (fun _ : Fin N => K.toMeasure)
  let F (r : Fin N → ℕ+) := (gapPrefixSum r m : ℝ) ^ q
  obtain ⟨hF, hFB⟩ := gap_prefix_fractional_moment K q hq0 hq1 N m hi
  have hR : Integrable
      (fun r : Fin N → ℕ+ => (N : ℝ) ^ (-q) * F r + Real.exp (-a * (m : ℝ))) μ :=
    (hF.const_mul _).add (integrable_const _)
  have hpen : Integrable
      (fun r : Fin N → ℕ+ => Real.exp (-a * (finite_gap_count r N : ℝ))) μ :=
    finite_count_integrable K a N N
  rw [renewal_count_transform_eq_finite]
  change (∫ r : Fin N → ℕ+, Real.exp (-a * (finite_gap_count r N : ℝ)) ∂μ) ≤ _
  calc
    _ ≤ ∫ r : Fin N → ℕ+, (N : ℝ) ^ (-q) * F r + Real.exp (-a * (m : ℝ)) ∂μ :=
      integral_mono hpen hR (fun r => count_penalty_pointwise_bound r m hm hN a q ha hq0)
    _ = (N : ℝ) ^ (-q) * (∫ r : Fin N → ℕ+, F r ∂μ) + Real.exp (-a * (m : ℝ)) := by
      rw [integral_add (hF.const_mul _) (integrable_const _), integral_const_mul]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      rfl
    _ ≤ (N : ℝ) ^ (-q) *
        ((m : ℝ) * (∫ n : ℕ+, (n : ℝ) ^ q ∂K.toMeasure)) + Real.exp (-a * (m : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hFB (Real.rpow_nonneg (Nat.cast_nonneg _) _)) le_rfl
    _ = _ := by ring

end
end LeanPractice.PathOverlap.Internal.RenewalDecay
