module

public import LeanPractice.PathOverlap.Internal.SubGaussianConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer centered convergence from an integrable approximation. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal

public section

theorem centered_convergence_of_approximation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (H G : ℕ → Ω → ℝ)
    (hH : ∀ n, Integrable (H n) P) (hG : ∀ n, Integrable (G n) P)
    (happrox : Tendsto (fun n => ∫ z, |H n z - G n z| ∂P) atTop (𝓝 0))
    (heq : ∀ᵐ z ∂P, ∀ᶠ n in atTop, H n z = G n z)
    (hGae : ∀ᵐ z ∂P, Tendsto (fun n => G n z - ∫ w, G n w ∂P) atTop (𝓝 0))
    (hGmean : Tendsto (fun n => ∫ z, |G n z - ∫ w, G n w ∂P| ∂P) atTop (𝓝 0)) :
    (∀ᵐ z ∂P, Tendsto (fun n => H n z - ∫ w, H n w ∂P) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∫ z, |H n z - ∫ w, H n w ∂P| ∂P) atTop (𝓝 0) := by
  have hMeanBound (n : ℕ) : |(∫ z, H n z ∂P) - ∫ z, G n z ∂P| ≤
      ∫ z, |H n z - G n z| ∂P := by
    calc
      _ = |∫ z, H n z - G n z ∂P| :=
        congrArg abs (integral_sub (hH n) (hG n)).symm
      _ ≤ _ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z => H n z - G n z)
  have hMeanAbs : Tendsto (fun n => |(∫ z, H n z ∂P) - ∫ z, G n z ∂P|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _)
      (Eventually.of_forall hMeanBound) happrox
  have hMean : Tendsto (fun n => (∫ z, H n z ∂P) - ∫ z, G n z ∂P) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using hMeanAbs
  constructor
  · filter_upwards [heq, hGae] with z hzeq hz
    have ht : Tendsto (fun n => (G n z - ∫ w, G n w ∂P) -
        ((∫ w, H n w ∂P) - ∫ w, G n w ∂P)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [sub_zero] using hz.sub hMean
    apply ht.congr'
    exact hzeq.mono fun n hn => by dsimp only; rw [hn]; ring
  · have hBound (n : ℕ) : (∫ z, |H n z - ∫ w, H n w ∂P| ∂P) ≤
        2 * (∫ z, |H n z - G n z| ∂P) + ∫ z, |G n z - ∫ w, G n w ∂P| ∂P := by
      let A (z : Ω) := |H n z - G n z|
      let B (z : Ω) := |G n z - ∫ w, G n w ∂P|
      let c : ℝ := |(∫ w, G n w ∂P) - ∫ w, H n w ∂P|
      have hAi : Integrable A P := ((hH n).sub (hG n)).abs
      have hBi : Integrable B P := ((hG n).sub (integrable_const _)).abs
      have hci : Integrable (fun _ : Ω => c) P := integrable_const _
      have hpoint (z : Ω) : |H n z - ∫ w, H n w ∂P| ≤ (A z + B z) + c := by
        have hid : H n z - ∫ w, H n w ∂P =
            ((H n z - G n z) + (G n z - ∫ w, G n w ∂P)) +
              ((∫ w, G n w ∂P) - ∫ w, H n w ∂P) := by ring
        rw [hid]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hcle : c ≤ ∫ z, A z ∂P := by
        have h := hMeanBound n
        simpa only [c, abs_sub_comm] using h
      calc
        _ ≤ ∫ z, (A z + B z) + c ∂P :=
          integral_mono ((hH n).sub (integrable_const _)).abs ((hAi.add hBi).add hci) hpoint
        _ = ((∫ z, A z ∂P) + ∫ z, B z ∂P) + c := by
          calc
            _ = (∫ z, A z + B z ∂P) + (∫ _ : Ω, c ∂P) := integral_add (hAi.add hBi) hci
            _ = _ := by
              rw [integral_const, probReal_univ, one_smul]
              exact congrArg (fun r : ℝ => r + c) (integral_add hAi hBi)
        _ ≤ _ := by linarith only [hcle]
    apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun z => abs_nonneg _)
      (Eventually.of_forall hBound)
    simpa only [mul_zero, add_zero] using (happrox.const_mul 2).add hGmean

theorem convergence_of_centered_convergence {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (H : ι → Ω → ℝ) (l : Filter ι)
    (hH : ∀ i, Integrable (H i) P) (f : ℝ)
    (hMean : Tendsto (fun i => ∫ z, H i z ∂P) l (𝓝 f))
    (hAe : ∀ᵐ z ∂P, Tendsto (fun i => H i z - ∫ w, H i w ∂P) l (𝓝 0))
    (hL1 : Tendsto (fun i => ∫ z, |H i z - ∫ w, H i w ∂P| ∂P) l (𝓝 0)) :
    (∀ᵐ z ∂P, Tendsto (fun i => H i z) l (𝓝 f)) ∧
      (∀ i, Integrable (fun z => |H i z - f|) P) ∧
      Tendsto (fun i => ∫ z, |H i z - f| ∂P) l (𝓝 0) := by
  have hAbsInt (i : ι) : Integrable (fun z => |H i z - f|) P :=
    ((hH i).sub (integrable_const _)).abs
  constructor
  · filter_upwards [hAe] with z hz
    have ht : Tendsto (fun i => (H i z - ∫ w, H i w ∂P) + ∫ w, H i w ∂P) l (𝓝 f) := by
      simpa only [zero_add] using hz.add hMean
    exact ht.congr' (Eventually.of_forall fun i => sub_add_cancel _ _)
  · refine ⟨hAbsInt, ?_⟩
    have hBound (i : ι) : (∫ z, |H i z - f| ∂P) ≤
        (∫ z, |H i z - ∫ w, H i w ∂P| ∂P) + |(∫ w, H i w ∂P) - f| := by
      have hCi : Integrable (fun z => |H i z - ∫ w, H i w ∂P|) P :=
        ((hH i).sub (integrable_const _)).abs
      have hKi : Integrable (fun _ : Ω => |(∫ w, H i w ∂P) - f|) P := integrable_const _
      calc
        _ ≤ ∫ z, |H i z - ∫ w, H i w ∂P| + |(∫ w, H i w ∂P) - f| ∂P :=
          integral_mono (hAbsInt i) (hCi.add hKi) fun z => by
            calc
              _ = |(H i z - ∫ w, H i w ∂P) + ((∫ w, H i w ∂P) - f)| := by congr 1; ring
              _ ≤ _ := abs_add_le _ _
        _ = _ := by
          calc
            _ = (∫ z, |H i z - ∫ w, H i w ∂P| ∂P) +
                (∫ _ : Ω, |(∫ w, H i w ∂P) - f| ∂P) := integral_add hCi hKi
            _ = _ := by simp only [integral_const, probReal_univ, one_smul]
    have hAbs : Tendsto (fun i => |(∫ z, H i z ∂P) - f|) l (𝓝 (0 : ℝ)) := by
      have h := (continuous_abs.tendsto (f - f)).comp (hMean.sub_const f)
      simpa only [Function.comp_def, sub_self, abs_zero] using h
    apply squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun z => abs_nonneg _)
      (Eventually.of_forall hBound)
    simpa only [add_zero] using hL1.add hAbs

end
end LeanPractice.PathOverlap.Internal
