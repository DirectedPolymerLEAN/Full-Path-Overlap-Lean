module

public import LeanPractice.PathOverlap.Internal.LocalFreeEnergy
public import Mathlib.Probability.Moments.MGFAnalytic
import LeanPractice.PathOverlap.Internal.QuantitativeTemperature.Comparison
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous

/-! Compare the two values using the right derivative on the underlying real
interval. The clamped temperature coordinate equals its argument near every
point where the derivative is used. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LeanPractice.PathOverlap.Internal.QuantitativeTemperature
public section

theorem compare_admissible {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    {a b k : ℝ} (hk : 0 < k) (ha : 0 < a)
    (hI : Icc a b ⊆ interior (integrableExpSet id ν))
    (β β' : AdmissibleTemperature ν) (hl : a < β.val) (hr : β'.val < b)
    (hpos : 0 < β'.val - β.val) (hclose : β'.val - β.val ≤ k⁻¹) :
    let F := normalizedFreeEnergy hd ν hmean hsecond hexp
    F β' ≤ 0 →
    (∀ θ : AdmissibleTemperature ν, θ.val ∈ Ioo a b →
      ∃ m : ℝ, Tendsto
        (fun t : AdmissibleTemperature ν => (F t - F θ) / (t.val - θ.val))
        (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] θ.val)) (𝓝 m) ∧
        m ≤ k * F θ) →
    1 - k / 2 * (β'.val - β.val) ∈ Ioo (0 : ℝ) 1 ∧
      (1 - k / 2 * (β'.val - β.val)) * F β' ≤ F β := by
  intro F hneg hdF
  have hlt := sub_pos.mp hpos
  have hab := ((hl.trans hlt).trans hr).le
  have hJ : Icc a b ⊆ {t : ℝ | 0 < t ∧ t ∈ integrableExpSet id ν} :=
    fun _ ht => ⟨ha.trans_le ht.1, interior_subset (hI ht)⟩
  let T := intervalTemperature a b hab hJ
  let G (t : ℝ) := F (T t)
  have hsub : Icc β.val β'.val ⊆ Ioo a b :=
    fun _ hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩
  have hG : ContinuousOn G (Icc β.val β'.val) := by
    have hf := (originalFreeEnergy_convexOn_interval hd ν hmean hsecond hexp
      a b hab hJ).continuousOn_interior
    rw [interior_Icc] at hf
    have hA : ContinuousOn (cgf id ν) (Ioo a b) := fun _ ht =>
      (analyticAt_cgf (hI (Ioo_subset_Icc_self ht))).continuousAt.continuousWithinAt
    apply ((hf.sub hA).mono hsub).congr
    intro x hx
    dsimp only [G, F, normalizedFreeEnergy, T, Pi.sub_apply]
    rw [intervalTemperature_val a b hab hJ (Ioo_subset_Icc_self (hsub hx))]
  have hdG (x : ℝ) (hx : x ∈ Ico β.val β'.val) :
      ∃ m : ℝ, HasDerivWithinAt G m (Ioi x) x ∧ m ≤ k * G x := by
    have hi := hsub (Ico_subset_Icc_self hx)
    have hTx : (T x).val = x :=
      intervalTemperature_val a b hab hJ (Ioo_subset_Icc_self hi)
    obtain ⟨m, hm, hbound⟩ := hdF (T x) (by rw [hTx]; exact hi)
    refine ⟨m, ?_, hbound⟩
    have hnear : ∀ᶠ y : ℝ in 𝓝[>] x, (T y).val = y :=
      (show ∀ᶠ y : ℝ in 𝓝[>] x, y ∈ Icc a b from
        nhdsWithin_le_nhds (Icc_mem_nhds hi.1 hi.2)).mono fun y hy =>
          intervalTemperature_val a b hab hJ hy
    rw [hTx] at hm
    have hT : Tendsto T (𝓝[>] x)
        (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] x)) :=
      tendsto_comap_iff.mpr (tendsto_id.congr' (hnear.mono fun _ h => h.symm))
    apply (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x from lt_irrefl _)).mpr
    apply (hm.comp hT).congr'
    filter_upwards [hnear] with y hy
    simp only [Function.comp_def, slope_def_field, G, hy]
  have hTβ : T β.val = β := intervalTemperature_eq a b hab hJ β ⟨hl.le, (hlt.trans hr).le⟩
  have hTβ' : T β'.val = β' := intervalTemperature_eq a b hab hJ β' ⟨(hl.trans hlt).le, hr.le⟩
  have hG' : G β'.val ≤ 0 := by rw [show G β'.val = F β' from congrArg F hTβ']; exact hneg
  simpa only [G, hTβ, hTβ'] using linear_comparison hk hpos hclose hG' hG hdG

end
end LeanPractice.PathOverlap.Internal.QuantitativeTemperature
