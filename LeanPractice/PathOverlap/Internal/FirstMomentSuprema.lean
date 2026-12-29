module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-! A mean-one sequence tending to zero cannot have an integrable envelope. -/
open MeasureTheory Filter
open scoped ENNReal Topology
namespace LeanPractice.PathOverlap.Internal
public section

theorem not_integrable_envelope_of_integral_one_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : ℕ → Ω → ℝ)
    (hf : ∀ n, Integrable (f n) P) (hmean : ∀ n, (∫ z, f n z ∂P) = 1)
    (hlim : ∀ᵐ z ∂P, Tendsto (fun n => f n z) atTop (𝓝 (0 : ℝ)))
    (g : Ω → ℝ) (hdom : ∀ n, ∀ᵐ z ∂P, ‖f n z‖ ≤ g z) : ¬ Integrable g P := by
  intro hg
  have hconv := tendsto_integral_of_dominated_convergence g
    (fun n => (hf n).aestronglyMeasurable) hg hdom hlim
  simp only [integral_zero] at hconv
  have heq : (fun n => ∫ z, f n z ∂P) = fun _ : ℕ => (1 : ℝ) := funext hmean
  rw [heq] at hconv
  have hzero : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hconv
  exact one_ne_zero hzero

theorem lintegral_iSup_ofReal_eq_top_of_integral_one_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : ℕ → Ω → ℝ)
    (hf : ∀ n, Integrable (f n) P) (hfn : ∀ n z, 0 ≤ f n z)
    (hmean : ∀ n, (∫ z, f n z ∂P) = 1)
    (hlim : ∀ᵐ z ∂P, Tendsto (fun n => f n z) atTop (𝓝 (0 : ℝ))) :
    (∫⁻ z, ⨆ n : ℕ, ENNReal.ofReal (f n z) ∂P) = ⊤ := by
  by_contra hfinite
  let F := fun z => ⨆ n : ℕ, ENNReal.ofReal (f n z)
  have hFm : AEMeasurable F P := AEMeasurable.iSup (fun n => (hf n).aemeasurable.ennreal_ofReal)
  have hFtop : ∀ᵐ z ∂P, F z < ⊤ := ae_lt_top' hFm hfinite
  have hFi : Integrable (fun z => (F z).toReal) P := integrable_toReal_of_lintegral_ne_top hFm hfinite
  apply not_integrable_envelope_of_integral_one_tendsto_zero P f hf hmean hlim
    (fun z => (F z).toReal) _ hFi
  intro n
  filter_upwards [hFtop] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (hfn n z)]
  have h := ENNReal.toReal_mono hz.ne (le_iSup (fun k : ℕ => ENNReal.ofReal (f k z)) n)
  simpa only [ENNReal.toReal_ofReal (hfn n z)] using h

theorem lintegral_iSup_ofReal_le_mul_of_integral_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f g : ℕ → Ω → ℝ)
    (hf : ∀ n, Integrable (f n) P) (hg : ∀ n, Integrable (g n) P)
    (hfn : ∀ n z, 0 ≤ f n z) (hgn : ∀ n z, 0 ≤ g n z)
    (hmono : ∀ z, Monotone (fun n => f n z)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n, (∫ z, f n z ∂P) ≤ C * (∫ z, g n z ∂P)) :
    (∫⁻ z, ⨆ n : ℕ, ENNReal.ofReal (f n z) ∂P) ≤
      ENNReal.ofReal C * (∫⁻ z, ⨆ n : ℕ, ENNReal.ofReal (g n z) ∂P) := by
  rw [lintegral_iSup' (fun n => (hf n).aemeasurable.ennreal_ofReal)
    (Eventually.of_forall (fun z n m hnm => ENNReal.ofReal_le_ofReal (hmono z hnm)))]
  apply iSup_le
  intro n
  calc
    _ = ENNReal.ofReal (∫ z, f n z ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hf n) (Eventually.of_forall (hfn n))).symm
    _ ≤ ENNReal.ofReal (C * (∫ z, g n z ∂P)) := ENNReal.ofReal_le_ofReal (hbound n)
    _ = ENNReal.ofReal C * (∫⁻ z, ENNReal.ofReal (g n z) ∂P) := by
      rw [ENNReal.ofReal_mul hC, ofReal_integral_eq_lintegral_ofReal (hg n) (Eventually.of_forall (hgn n))]
    _ ≤ _ := by
      gcongr
      exact le_iSup (fun m : ℕ => ENNReal.ofReal (g m z)) n

end
end LeanPractice.PathOverlap.Internal
