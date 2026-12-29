module

public import LeanPractice.PathOverlap.Internal.ProductConcentration
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Absolute first moments and almost-sure convergence from sub-Gaussian tails. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal

public section

theorem integral_abs_le_of_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c P) (t : ℝ) (ht : 0 < t) :
    (∫ z, |X z| ∂P) ≤ 2 * Real.exp ((c : ℝ) * t ^ 2 / 2) / t := by
  have hpoint (x : ℝ) : |x| ≤ (Real.exp (t * x) + Real.exp (-t * x)) / t := by
    apply (le_div_iff₀ ht).2
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      have he := Real.add_one_le_exp (t * x)
      have hp := Real.exp_pos (-t * x)
      nlinarith only [he, hp]
    · rw [abs_of_neg (not_le.mp hx)]
      have he := Real.add_one_le_exp (-t * x)
      have hp := Real.exp_pos (t * x)
      nlinarith only [he, hp]
  have hE : Integrable (fun z => (Real.exp (t * X z) + Real.exp (-t * X z)) / t) P :=
    ((h.integrable_exp_mul t).add (h.integrable_exp_mul (-t))).div_const t
  have hAbs : Integrable (fun z => |X z|) P := by
    have hm : AEStronglyMeasurable (fun z => |X z|) P := by
      simpa only [Real.norm_eq_abs] using h.aestronglyMeasurable.norm
    apply hE.mono' hm
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_abs]
      exact hpoint (X z)
  calc
    _ ≤ ∫ z, (Real.exp (t * X z) + Real.exp (-t * X z)) / t ∂P :=
      integral_mono hAbs hE fun z => hpoint (X z)
    _ = (mgf X P t + mgf X P (-t)) / t := by
      rw [integral_div, integral_add (h.integrable_exp_mul t) (h.integrable_exp_mul (-t))]
      rfl
    _ ≤ (Real.exp ((c : ℝ) * t ^ 2 / 2) + Real.exp ((c : ℝ) * (-t) ^ 2 / 2)) / t :=
      div_le_div_of_nonneg_right (add_le_add (h.mgf_le t) (h.mgf_le (-t))) ht.le
    _ = _ := by rw [neg_sq, ← two_mul]

theorem integral_abs_le_of_subgaussian_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (σ : ℝ≥0)
    (hσ : 0 < (σ : ℝ)) (h : HasSubgaussianMGF X (σ ^ 2) P) :
    (∫ z, |X z| ∂P) ≤ 2 * Real.exp (1 / 2 : ℝ) * (σ : ℝ) := by
  have hb := integral_abs_le_of_subgaussian h (1 / (σ : ℝ)) (one_div_pos.mpr hσ)
  have he : (σ : ℝ) ^ 2 * (1 / (σ : ℝ)) ^ 2 / 2 = (1 / 2 : ℝ) := by
    field_simp
  change (∫ z, |X z| ∂P) ≤
    2 * Real.exp ((σ : ℝ) ^ 2 * (1 / (σ : ℝ)) ^ 2 / 2) / (1 / (σ : ℝ)) at hb
  rw [he] at hb
  simpa only [one_div, div_inv_eq_mul] using hb

theorem measureReal_abs_ge_le_of_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c P) (ε : ℝ) (hε : 0 ≤ ε) :
    P.real {z | ε ≤ |X z|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (c : ℝ))) := by
  have hset : {z | ε ≤ |X z|} = {z | ε ≤ X z} ∪ {z | ε ≤ -X z} := by
    ext z
    change ε ≤ |X z| ↔ ε ≤ X z ∨ ε ≤ -X z
    by_cases hx : 0 ≤ X z
    · rw [abs_of_nonneg hx]
      constructor
      · exact Or.inl
      · rintro (hl | hr)
        · exact hl
        · linarith only [hr, hx]
    · rw [abs_of_neg (not_le.mp hx)]
      constructor
      · exact Or.inr
      · rintro (hl | hr)
        · linarith only [hl, hx]
        · exact hr
  rw [hset]
  calc
    _ ≤ P.real {z | ε ≤ X z} + P.real {z | ε ≤ -X z} := measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * (c : ℝ))) + Real.exp (-ε ^ 2 / (2 * (c : ℝ))) :=
      add_le_add (h.measure_ge_le hε) (h.neg.measure_ge_le hε)
    _ = _ := (two_mul _).symm

theorem ae_tendsto_zero_of_summable_tails {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hs : ∀ ε : ℝ, 0 < ε → Summable (fun n => P.real {z | ε ≤ |X n z|})) :
    ∀ᵐ z ∂P, Tendsto (fun n => X n z) atTop (𝓝 0) := by
  have hE (m : ℕ) : ∀ᵐ z ∂P, ∀ᶠ n in atTop, |X n z| < 1 / (m + 1 : ℝ) := by
    have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    have htop : (∑' n, P {z | 1 / (m + 1 : ℝ) ≤ |X n z|}) ≠ ∞ := by
      have h := (hs _ hpos).tsum_ofReal_ne_top
      simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
    exact (ae_eventually_notMem htop).mono fun z hz =>
      hz.mono fun n hn => lt_of_not_ge hn
  filter_upwards [ae_all_iff.2 hE] with z hz
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact (hz m).mono fun n hn => by
    simpa only [Real.dist_eq, sub_zero] using hn.trans hm

end
end LeanPractice.PathOverlap.Internal
