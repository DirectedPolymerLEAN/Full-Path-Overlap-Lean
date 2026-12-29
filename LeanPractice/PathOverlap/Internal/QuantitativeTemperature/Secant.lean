module

public import LeanPractice.PathOverlap.Internal.PositiveCesaroMean
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! A two-point version of the secant argument in Internal.ConvexSecantLimits.
Only the finite-volume limits at the two specified positive temperatures are needed. -/

open Set Filter
open scoped BigOperators Topology

namespace LeanPractice.PathOverlap.Internal.QuantitativeTemperature
public section

theorem limit_gap_at_pair
    (g : ℕ+ → ℝ → ℝ) (R : ℕ+ → ℝ) (s t fs ft A m C c : ℝ)
    (hst : s < t) (hc : 0 < c) (hC : 0 ≤ C)
    (hconv : ∀ N, ConvexOn ℝ univ (g N))
    (hdiff : ∀ N, DifferentiableAt ℝ (g N) t)
    (hs : Tendsto (fun N => g N s) atTop (𝓝 fs))
    (ht : Tendsto (fun N => g N t) atTop (𝓝 ft))
    (hresponse : ∀ N, c * R N ≤ m - deriv (g N) t)
    (hgap : ∀ N : ℕ+, -(g N t - A) ≤ (C / (N.val : ℝ)) *
      ∑ n : ↥(Finset.Icc (1 : ℕ) N.val),
        R ⟨n.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp n.property).1⟩) :
    -(ft - A) ≤ (C / c) * (m - (ft - fs) / (t - s)) := by
  have hR (n : ℕ+) : R n ≤ (m - (g n t - g n s) / (t - s)) / c := by
    have hd := (hconv n).slope_le_deriv (mem_univ s) (mem_univ t) hst (hdiff n)
    rw [slope_def_field] at hd
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    linarith only [hresponse n, hd]
  have hquot := ((positiveCesaroMean_tendsto ht).sub
    (positiveCesaroMean_tendsto hs)).div_const (t - s)
  have hright := ((tendsto_const_nhds (x := m)).sub hquot).const_mul (C / c)
  apply le_of_tendsto_of_tendsto ((ht.sub_const A).neg) hright
  refine Eventually.of_forall fun N => ?_
  have hN : 0 < (N.val : ℝ) := Nat.cast_pos.mpr N.property
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun (n : ↥(Finset.Icc (1 : ℕ) N.val)) _ =>
      hR ⟨n.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp n.property).1⟩)
  have hcard : (Fintype.card ↥(Finset.Icc (1 : ℕ) N.val) : ℝ) = (N.val : ℝ) := by
    simp only [Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel]
  have halg := finite_mean_secant_defect
    (fun n : ↥(Finset.Icc (1 : ℕ) N.val) => g
      ⟨n.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp n.property).1⟩ t)
    (fun n : ↥(Finset.Icc (1 : ℕ) N.val) => g
      ⟨n.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp n.property).1⟩ s)
    m C c N.val (t - s) hcard hN.ne' hc.ne' (sub_pos.mpr hst).ne'
  exact (hgap N).trans
    ((mul_le_mul_of_nonneg_left hsum (div_nonneg hC hN.le)).trans_eq halg)

end
end LeanPractice.PathOverlap.Internal.QuantitativeTemperature
