module

public import LeanPractice.PathOverlap.Internal.ConvexSecantLimits
public import LeanPractice.PathOverlap.AuxiliaryFiniteVolumeDefinitions
import Mathlib.Tactic.Linarith

/-! A convex-contact argument and the exact zero-perturbation overlap identity. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem overlap_tendsto_zero_of_convex_contact
    (g : ℕ+ → ℝ → ℝ) (f a : ℝ → ℝ) (R : ℕ+ → ℝ) (c : ℝ) (hc : 0 < c)
    (hR : ∀ N, 0 ≤ R N)
    (hconv : ∀ N, ConvexOn ℝ univ (g N))
    (hdiff : ∀ N, DifferentiableAt ℝ (g N) 0)
    (hlim : ∀ t, Tendsto (fun N => g N t) atTop (𝓝 (f t)))
    (hupper : ∀ t, f t ≤ a t) (hzero : f 0 = a 0)
    (ha : HasDerivAt a (deriv a 0) 0)
    (hresponse : ∀ N, c * R N ≤ deriv a 0 - deriv (g N) 0) :
    Tendsto R atTop (𝓝 (0 : ℝ)) := by
  apply tendsto_order.2
  constructor
  · intro v hv
    exact Eventually.of_forall fun N => hv.trans_le (hR N)
  · intro v hv
    have hcv : 0 < c * v := mul_pos hc hv
    have hlt : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
    have hAnnL := (hasDerivWithinAt_iff_tendsto_slope'
      (show (0 : ℝ) ∉ Iio 0 from lt_irrefl _)).mp
      (ha.hasDerivWithinAt (s := Iio 0))
    have hq : Tendsto (fun t : ℝ => (a 0 - a t) / (0 - t))
        (𝓝[<] (0 : ℝ)) (𝓝 (deriv a 0)) := by
      apply hAnnL.congr'
      exact Eventually.of_forall fun t => by
        simp only [slope_def_field]
        rw [← neg_sub (a t) (a 0), ← neg_sub t 0, neg_div_neg_eq]
    have hB : Tendsto (fun t : ℝ => deriv a 0 - (a 0 - a t) / (0 - t))
        (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := deriv a 0)).sub hq
    have hsmall : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), deriv a 0 - (a 0 - a t) / (0 - t) < c * v :=
      hB.eventually (Iio_mem_nhds hcv)
    obtain ⟨t, ht, hsmallt⟩ := (hlt.and hsmall).exists
    have hδ : 0 < 0 - t := sub_pos.2 ht
    have hseq := (tendsto_const_nhds (x := deriv a 0)).sub
      (((hlim 0).sub (hlim t)).div_const (0 - t))
    have hBlim : deriv a 0 - (f 0 - f t) / (0 - t) < c * v := by
      rw [hzero]
      exact (sub_le_sub_left
        (div_le_div_of_nonneg_right (sub_le_sub_left (hupper t) (a 0)) hδ.le)
        (deriv a 0)).trans_lt hsmallt
    have hev : ∀ᶠ N : ℕ+ in atTop, deriv a 0 - (g N 0 - g N t) / (0 - t) < c * v :=
      hseq.eventually (Iio_mem_nhds hBlim)
    filter_upwards [hev] with N hN
    have hs := (hconv N).slope_le_deriv (mem_univ t) (mem_univ 0) ht (hdiff N)
    have hs' : (g N 0 - g N t) / (0 - t) ≤ deriv (g N) 0 :=
      (slope_def_field (g N) t 0) ▸ hs
    exact lt_of_mul_lt_mul_left
      (((hresponse N).trans (sub_le_sub_left hs' (deriv a 0))).trans_lt hN) hc.le

theorem auxiliaryOverlap_zero {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) :
    auxiliaryOverlap hd β ω N 0 =
      expectedIntervalOverlap (N := N.val) hd β ω 1 N.val le_rfl
        (Nat.succ_le_of_lt N.property) le_rfl := by
  have hw {n : ℕ} (s : WalkSteps d n) :
      polymerPathWeight hd 1 (fun j => (β : ℝ) * ω j + 0 * boundedDisorderObservable (ω j)) s =
        polymerPathWeight hd β ω s := by
    simp only [polymerPathWeight, zero_mul, add_zero, NNReal.coe_one, one_mul, Finset.mul_sum]
  unfold auxiliaryOverlap expectedIntervalOverlap polymerVisitProbability polymerPathProbability
  simp only [hw]

end
end LeanPractice.PathOverlap.Internal
