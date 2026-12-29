module

public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFiniteFreeEnergy
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergy
public import Mathlib.Topology.Order.LeftRightNhds

import Drafts.PathOverlap.Frozen.DoubleMomentOverlapAverage
import LeanPractice.PathOverlap.Internal.QuantitativeTemperature.Coordinates
import LeanPractice.PathOverlap.Internal.QuantitativeTemperature.Response
import LeanPractice.PathOverlap.Internal.QuantitativeTemperature.RightLimit

/-!
A common coefficient for the comparison and the right derivative in
Remark 3.6. Use a larger positive interval so both prescribed endpoints
are interior points. All three constants are fixed before the dimension.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
open Internal Internal.QuantitativeTemperature
public section

theorem Internal.bounded_disorder_free_energy_comparison_and_right_derivative : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (_hbdd : ∃ B : ℝ, ∀ᵐ x ∂ν, |x| ≤ B)
  (βmin βmax : ℝ) (_hmin : 0 < βmin) (_hmax : βmin ≤ βmax),
  ∃ c r : ℝ, 0 < c ∧ 0 < r ∧
    ∀ (d : ℕ) (hd : 0 < d),
    let F := normalizedFreeEnergy hd ν hmean hsecond hexp
    (∀ β β' : AdmissibleTemperature ν,
      β.val ∈ Icc βmin βmax → β'.val ∈ Icc βmin βmax →
      0 < β'.val - β.val → β'.val - β.val ≤ r →
      1 - c * (β'.val - β.val) ∈ Ioo (0 : ℝ) 1 ∧
      (1 - c * (β'.val - β.val)) * F β' ≤ F β) ∧
    (∀ β : AdmissibleTemperature ν, β.val ∈ Icc βmin βmax → F β < 0 →
      ∃! m : ℝ, Tendsto
        (fun t : AdmissibleTemperature ν => (F t - F β) / (t.val - β.val))
        (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val)) (𝓝 m) ∧
        m ≤ c * F β ∧ c * F β < 0)
) := by
  intro ν _ hm hs he hbounded βmin βmax hmin hmax
  obtain ⟨B, hB⟩ := hbounded
  have hAll (t : ℝ) : t ∈ integrableExpSet id ν :=
    integrable_exp_mul_of_mem_Icc (a := -B) (b := B) (X := id) aemeasurable_id
      (hB.mono fun _ hx => abs_le.mp hx)
  have hdom : integrableExpSet id ν = univ := eq_univ_iff_forall.mpr hAll
  let a := βmin / 2
  let b := βmax + 1
  have ha : 0 < a := half_pos hmin
  have hleft : a < βmin := half_lt_self hmin
  have hright : βmax < b := lt_add_one _
  have hab := (hleft.trans_le hmax).trans hright
  have hI : Icc a b ⊆ interior (integrableExpSet id ν) := by
    rw [hdom, interior_univ]
    exact subset_univ _
  obtain ⟨C, hC, hAverage⟩ :=
    neg_normalized_free_energy_le_overlap_average_of_double_moment.{0}
      ν hm hs he a b ha hab hI (hAll (2 * b))
  obtain ⟨c, hc, hsec⟩ := secant_of_finite_average ν hm hs he a b ha hab hI
  let D := C / c
  have hD : 0 < D := div_pos hC hc
  let k := D⁻¹
  have hk : 0 < k := inv_pos.mpr hD
  refine ⟨k / 2, k⁻¹, half_pos hk, inv_pos.mpr hk, ?_⟩
  intro d hd F
  let Ω := (ℕ+ × LatticeSite d) → ℝ
  let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let X (j : ℕ+ × LatticeSite d) (z : Ω) := z j
  have hi : iIndepFun X Q := canonical_disorder_iIndepFun d ν
  have hl : ∀ j, IdentDistrib (X j) id Q ν := canonical_disorder_identDistrib d ν
  have hsub : Icc βmin βmax ⊆ Ioo a b :=
    fun _ hx => ⟨hleft.trans_le hx.1, hx.2.trans_lt hright⟩
  have hdiff (β : AdmissibleTemperature ν) (hβ : β.val ∈ Ioo a b) :
      ∃ m : ℝ, Tendsto
        (fun t : AdmissibleTemperature ν => (F t - F β) / (t.val - β.val))
        (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val)) (𝓝 m) ∧
        m ≤ k * F β := by
    apply right_bound hd ν hm hs he hD hI β hβ
    intro t ht hbt
    exact hsec d hd β t ht hbt C hC.le (hAverage d hd Ω Q X hi hl t.val ht)
  constructor
  · intro β β' hβ hβ' hpos hclose
    have hF : F β' ≤ 0 :=
      (normalizedFreeEnergy_spec hd ν hm hs he Ω Q X hi hl β').2.2.2.2.2.2.1
    exact compare_admissible hd ν hm hs he hk ha hI β β' (hsub hβ).1 (hsub hβ').2
      hpos hclose hF hdiff
  · intro β hβ hneg
    obtain ⟨m, hlim, hm'⟩ := hdiff β (hsub hβ)
    have hsmall : m ≤ k / 2 * F β :=
      hm'.trans (mul_le_mul_of_nonpos_right (half_le_self hk.le) hneg.le)
    refine ⟨m, ⟨hlim, hsmall, mul_neg_of_pos_of_neg (half_pos hk) hneg⟩, ?_⟩
    intro n hn
    let := admissible_filter_neBot β (hI (Ioo_subset_Icc_self (hsub hβ)))
      (𝓝[>] β.val) nhdsWithin_le_nhds
    exact tendsto_nhds_unique hn.1 hlim

end
end LeanPractice.PathOverlap
