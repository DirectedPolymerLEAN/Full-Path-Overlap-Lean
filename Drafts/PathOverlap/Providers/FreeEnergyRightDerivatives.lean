module
public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Topology.Order.LeftRightNhds
import LeanPractice.PathOverlap.Internal.LocalFreeEnergy
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap.Internal

public theorem exists_unique_free_energy_right_derivatives : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d)
  (β : AdmissibleTemperature ν)
  (hβ : β.val ∈ interior (integrableExpSet id ν)),
  let f : AdmissibleTemperature ν → ℝ :=
    originalFreeEnergy hd ν hmean hsecond hexp
  let F : AdmissibleTemperature ν → ℝ :=
    normalizedFreeEnergy hd ν hmean hsecond hexp
  HasDerivAt (cgf id ν) (deriv (cgf id ν) β.val) β.val ∧
  ∃! slopes : ℝ × ℝ,
    Tendsto
      (fun t : AdmissibleTemperature ν =>
        (f t - f β) / (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val))
      (𝓝 slopes.1) ∧
    Tendsto
      (fun t : AdmissibleTemperature ν =>
        (F t - F β) / (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val))
      (𝓝 slopes.2) ∧
    deriv (cgf id ν) β.val - slopes.1 = -slopes.2
) :=
by
  intro ν _ hmean hsecond hexp d hd β hβ
  dsimp only
  have hAnn : HasDerivAt (cgf id ν) (deriv (cgf id ν) β.val) β.val :=
    (analyticAt_cgf hβ).differentiableAt.hasDerivAt
  refine ⟨hAnn, ?_⟩
  obtain ⟨a, b, ha, hb, hI'⟩ := exists_temperature_interval β hβ
  have hab : a ≤ b := ha.le.trans hb.le
  have hI : Icc a b ⊆ {t : ℝ | 0 < t ∧ t ∈ integrableExpSet id ν} :=
    fun t ht => ⟨(hI' ht).1, interior_subset (hI' ht).2⟩
  let θ := intervalTemperature a b hab hI
  let g := fun t => originalFreeEnergy hd ν hmean hsecond hexp (θ t)
  have hθβ : θ β.val = β := intervalTemperature_eq a b hab hI β ⟨ha.le, hb.le⟩
  have hcv : ConvexOn ℝ (Icc a b) g :=
    originalFreeEnergy_convexOn_interval hd ν hmean hsecond hexp a b hab hI
  have hint : β.val ∈ interior (Icc a b) := by
    rw [interior_Icc]
    exact ⟨ha, hb⟩
  let r := derivWithin g (Ioi β.val) β.val
  have hgr : Tendsto (fun t : ℝ => (g t - g β.val) / (t - β.val))
      (𝓝[>] β.val) (𝓝 r) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope' (show β.val ∉ Ioi β.val from
      lt_irrefl _)).mp (hcv.hasDerivWithinAt_rightDeriv_of_mem_interior hint)
    have heq : slope g β.val = (fun t : ℝ => (g t - g β.val) / (t - β.val)) := by
      funext t
      exact slope_def_field g β.val t
    rw [heq] at h
    exact h
  have hnear : ∀ᶠ t : AdmissibleTemperature ν in
      Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val),
      t.val ∈ Icc a b :=
    Filter.preimage_mem_comap (nhdsWithin_le_nhds (Icc_mem_nhds ha hb))
  have hf : Tendsto (fun t : AdmissibleTemperature ν =>
      (originalFreeEnergy hd ν hmean hsecond hexp t -
        originalFreeEnergy hd ν hmean hsecond hexp β) / (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val)) (𝓝 r) := by
    apply (hgr.comp Filter.tendsto_comap).congr'
    filter_upwards [hnear] with t ht
    change (g t.val - g β.val) / (t.val - β.val) = _
    dsimp only [g]
    rw [hθβ, show θ t.val = t from intervalTemperature_eq a b hab hI t ht]
  have hAnnr : Tendsto (fun t : AdmissibleTemperature ν =>
      (cgf id ν t.val - cgf id ν β.val) / (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val))
      (𝓝 (deriv (cgf id ν) β.val)) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope' (show β.val ∉ Ioi β.val from
      lt_irrefl _)).mp (hAnn.hasDerivWithinAt (s := Ioi β.val))
    simpa only [slope_def_field, Function.comp_def] using h.comp Filter.tendsto_comap
  have hF : Tendsto (fun t : AdmissibleTemperature ν =>
      (normalizedFreeEnergy hd ν hmean hsecond hexp t -
        normalizedFreeEnergy hd ν hmean hsecond hexp β) / (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val))
      (𝓝 (r - deriv (cgf id ν) β.val)) := by
    apply (hf.sub hAnnr).congr'
    exact Eventually.of_forall fun t => by dsimp only [normalizedFreeEnergy]; ring
  refine ⟨(r, r - deriv (cgf id ν) β.val), ⟨hf, hF, ?_⟩, ?_⟩
  · dsimp only
    ring
  · intro slopes hs
    let := admissible_filter_neBot β hβ (𝓝[>] β.val) nhdsWithin_le_nhds
    exact Prod.ext (tendsto_nhds_unique hs.1 hf) (tendsto_nhds_unique hs.2.1 hF)

end LeanPractice.PathOverlap.Internal
