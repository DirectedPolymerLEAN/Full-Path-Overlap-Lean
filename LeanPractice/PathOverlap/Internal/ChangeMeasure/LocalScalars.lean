module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.PNat.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! Scalar errors for one cutoff proportional to sqrt(log L). The fixed
coefficients and tolerance precede every length and endpoint. -/

open Filter
open scoped Topology
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem square_cutoff_division (C v x : ℝ) (hx : 0 < x) :
    C / (v * Real.sqrt x) ^ (2 : ℕ) = (C / v ^ (2 : ℕ)) / x := by
  rw [mul_pow, Real.sq_sqrt hx.le]
  ring

theorem variance_cutoff_division (C v x : ℝ) (hx : 0 < x) :
    C * x ^ (3 / 4 : ℝ) / (v * Real.sqrt x) ^ (2 : ℕ) =
      (C / v ^ (2 : ℕ)) * x ^ (-(1 / 4 : ℝ)) := by
  rw [mul_pow, Real.sq_sqrt hx.le]
  have he : (-(1 / 4 : ℝ)) = (3 / 4 : ℝ) - 1 := by norm_num
  rw [he, Real.rpow_sub hx, Real.rpow_one]
  ring

theorem local_cutoff_errors_eventually_small (v CF CV α δ : ℝ)
    (hα : 0 < α) (hδ : 0 < δ) :
    ∃ L0 : ℕ+, ∀ L : ℕ+, L0 ≤ L →
      4 ≤ L.val ∧
      (CF / (v * Real.sqrt (Real.log (L : ℝ))) ^ (2 : ℕ)) ^ α ≤ δ / 3 ∧
      CV * (Real.log (L : ℝ)) ^ (3 / 4 : ℝ) /
        (v * Real.sqrt (Real.log (L : ℝ))) ^ (2 : ℕ) ≤ δ / 3 := by
  have hcast : Tendsto (fun L : ℕ+ => (L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  have ht : Tendsto (fun L : ℕ+ => (CF / v ^ (2 : ℕ)) / Real.log (L : ℝ))
      atTop (𝓝 (0 : ℝ)) := Tendsto.div_atTop tendsto_const_nhds hlog
  have htp := ht.rpow_const_nhds_zero hα
  have hpower : Tendsto (fun L : ℕ+ => (Real.log (L : ℝ)) ^ (-(1 / 4 : ℝ)))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog
  have hvp : Tendsto (fun L : ℕ+ => (CV / v ^ (2 : ℕ)) *
      (Real.log (L : ℝ)) ^ (-(1 / 4 : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hpower)
  have hδ3 : 0 < δ / 3 := by positivity
  have hev : ∀ᶠ L : ℕ+ in atTop,
      4 ≤ L.val ∧
      (CF / (v * Real.sqrt (Real.log (L : ℝ))) ^ (2 : ℕ)) ^ α ≤ δ / 3 ∧
      CV * (Real.log (L : ℝ)) ^ (3 / 4 : ℝ) /
        (v * Real.sqrt (Real.log (L : ℝ))) ^ (2 : ℕ) ≤ δ / 3 := by
    filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop (4 : ℕ)),
      htp.eventually (eventually_lt_nhds hδ3), hvp.eventually (eventually_lt_nhds hδ3)] with L h4 htL hvL
    have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L.val)
    have hlogpos : 0 < Real.log (L : ℝ) := Real.log_pos hL1
    refine ⟨h4, ?_, ?_⟩
    · rw [square_cutoff_division CF v _ hlogpos]
      exact htL.le
    · rw [variance_cutoff_division CV v _ hlogpos]
      exact hvL.le
  exact eventually_atTop.mp hev

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
