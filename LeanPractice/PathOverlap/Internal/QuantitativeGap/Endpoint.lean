module

public import LeanPractice.PathOverlap.Internal.LocalFreeEnergy
public import Mathlib.Probability.Moments.MGFAnalytic
import LeanPractice.PathOverlap.Internal.QuantitativeTemperature.Comparison
import LeanPractice.PathOverlap.Internal.TemperatureMonotonicity.MomentContinuity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous

/-! Compare the two values using the right derivative on the underlying real
interval. The clamped temperature coordinate equals its argument near every
point where the derivative is used. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LeanPractice.PathOverlap.Internal.QuantitativeGap
open QuantitativeTemperature
public section

private theorem compare_interior {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    {a b k : ℝ} (ha : 0 < a)
    (hI : Icc a b ⊆ interior (integrableExpSet id ν))
    (β β' : AdmissibleTemperature ν) (hl : a < β.val) (hr : β'.val < b)
    (hpos : 0 < β'.val - β.val) :
    let F := normalizedFreeEnergy hd ν hmean hsecond hexp
    (∀ θ : AdmissibleTemperature ν, θ.val ∈ Ioo a b →
      ∃ m : ℝ, Tendsto
        (fun t : AdmissibleTemperature ν => (F t - F θ) / (t.val - θ.val))
        (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] θ.val)) (𝓝 m) ∧
        m ≤ k * F θ) →
    Real.exp (-k * (β'.val - β.val)) * F β' ≤ F β := by
  intro F hdF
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
  simpa only [G, hTβ, hTβ', neg_mul] using weighted_right_comparison hlt.le hG hdG

/-- Approach the upper temperature from below at a fixed finite horizon.
Only after that comparison do we send the horizon to infinity. -/
theorem compare_through_endpoint {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    {a b k : ℝ} (ha : 0 < a) (hb : b ∈ integrableExpSet id ν)
    (β β' : AdmissibleTemperature ν) (hl : a < β.val) (hr : β'.val ≤ b)
    (hlt : β.val < β'.val) :
    let F := normalizedFreeEnergy hd ν hmean hsecond hexp
    (∀ θ : AdmissibleTemperature ν, θ.val ∈ Ioo a b →
      ∃ m : ℝ, Tendsto
        (fun t : AdmissibleTemperature ν => (F t - F θ) / (t.val - θ.val))
        (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] θ.val)) (𝓝 m) ∧
        m ≤ k * F θ) →
    Real.exp (-k * (β'.val - β.val)) * F β' ≤ F β := by
  intro F hdF
  have hi := Ioo_zero_subset_interior_integrableExpSet_of_endpoint ν b hb
  have hne : ∀ᶠ t : ℝ in 𝓝[<] β'.val, t ∈ Ioo β.val β'.val := Ioo_mem_nhdsLT hlt
  have htn : Tendsto (fun t : ℝ => t) (𝓝[<] β'.val) (𝓝[Icc 0 b] β'.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, hne.mono fun t ht =>
      ⟨(β.property.1.trans ht.1).le, ht.2.le.trans hr⟩⟩
  have hlam := (continuousOn_cgf_zero_endpoint ν b hb β'.val ⟨β'.property.1.le,hr⟩).tendsto.comp htn
  have hw : Tendsto (fun t : ℝ => Real.exp (-k * (t - β.val))) (𝓝[<] β'.val)
      (𝓝 (Real.exp (-k * (β'.val - β.val)))) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const β.val |>.const_mul (-k)).rexp
  have lower (N : ℕ+) (t : AdmissibleTemperature ν) :
      canonicalFiniteCoordinate hd ν hexp N t.val - cgf id ν t.val ≤ F t := by
    let xi (j : ℕ+ × LatticeSite d) (z : (ℕ+ × LatticeSite d) → ℝ) := z j
    rw [canonicalFiniteCoordinate_eq hd ν hexp _ xi (canonical_disorder_iIndepFun d ν)
      (canonical_disorder_identDistrib d ν)]
    exact sub_le_sub_right
      (((originalFreeEnergy_spec hd ν hmean hsecond hexp _ _ xi
        (canonical_disorder_iIndepFun d ν) (canonical_disorder_identDistrib d ν) t).2.2.2.2.1 N).2) _
  apply le_of_tendsto ((canonicalFiniteCoordinate_tendsto hd ν hmean hsecond hexp β').sub_const
    (cgf id ν β'.val) |>.const_mul (Real.exp (-k * (β'.val - β.val))))
  refine Eventually.of_forall fun N => ?_
  have hfin := (canonicalFiniteCoordinate_differentiable hd ν hexp N
    β'.val).continuousAt.continuousWithinAt (s := Iio β'.val)
  apply le_of_tendsto (hw.mul (hfin.tendsto.sub hlam))
  filter_upwards [hne] with t ht
  have hlt' := ht.2.trans_le hr
  let τ : AdmissibleTemperature ν := ⟨t, β.property.1.trans ht.1,
    interior_subset (hi ⟨β.property.1.trans ht.1, hlt'⟩)⟩
  obtain ⟨b', htb', hb'⟩ := exists_between hlt'
  have hdom : Icc a b' ⊆ interior (integrableExpSet id ν) :=
    fun _ hx => hi ⟨ha.trans_le hx.1, hx.2.trans_lt hb'⟩
  refine (mul_le_mul_of_nonneg_left (lower N τ) (Real.exp_pos _).le).trans ?_
  exact compare_interior hd ν hmean hsecond hexp ha hdom β τ hl htb' (sub_pos.mpr ht.1)
    (fun θ hθ => hdF θ ⟨hθ.1, hθ.2.trans hb'⟩)

end
end LeanPractice.PathOverlap.Internal.QuantitativeGap
