module

public import LeanPractice.PathOverlap.Internal.NonnegativeDavisAlgebra
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic

/-! A first-moment maximal inequality for a nonnegative martingale started at one. -/

open MeasureTheory
open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem measurable_pathRunningAbsMaximum (ℱ : Filtration ℕ mΩ) (f : ℕ → Ω → ℝ)
    (hf : StronglyAdapted ℱ f) (n : ℕ) :
    @Measurable Ω ℝ (ℱ n) inferInstance (fun z => pathRunningAbsMaximum (fun k => f k z) n) := by
  let : MeasurableSpace Ω := ℱ n
  exact Finset.measurable_range_sup'' (fun k hk => continuous_abs.measurable.comp (hf.stronglyMeasurable_le hk).measurable)

theorem measurable_pathQuadraticVariation (ℱ : Filtration ℕ mΩ) (f : ℕ → Ω → ℝ)
    (hf : StronglyAdapted ℱ f) (n : ℕ) :
    @Measurable Ω ℝ (ℱ n) inferInstance (fun z => pathQuadraticVariation (fun k => f k z) n) := by
  let : MeasurableSpace Ω := ℱ n
  have h0 : Measurable (fun z => f 0 z ^ 2) :=
    (hf.stronglyMeasurable_le (Nat.zero_le n)).measurable.pow_const 2
  have hsum : Measurable (fun z => ∑ k ∈ Finset.range n, (f (k + 1) z - f k z) ^ 2) := by
    apply Finset.measurable_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact ((hf.stronglyMeasurable_le (Nat.succ_le_of_lt hk')).measurable.sub
      (hf.stronglyMeasurable_le hk'.le).measurable).pow_const 2
  simpa only [pathQuadraticVariation, Pi.add_def] using h0.add hsum

theorem integrable_pathRunningAbsMaximum (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (f : ℕ → Ω → ℝ) (hf : StronglyAdapted ℱ f) (hi : ∀ k, Integrable (f k) P) (n : ℕ) :
    Integrable (fun z => pathRunningAbsMaximum (fun k => f k z) n) P := by
  have hm := (measurable_pathRunningAbsMaximum ℱ f hf n).mono (ℱ.le n) le_rfl
  have hid := integrable_finsetSum (Finset.range (n + 1)) (fun k _ => (hi k).abs)
  apply hid.mono' hm.stronglyMeasurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    have h0 : 0 ≤ pathRunningAbsMaximum (fun k => f k z) n :=
      (abs_nonneg (f 0 z)).trans (abs_le_pathRunningAbsMaximum (fun k => f k z) n 0 (Nat.zero_le n))
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact Finset.sup'_le _ _ (fun k hk =>
      Finset.single_le_sum (fun i _ => abs_nonneg (f i z)) hk)

theorem integrable_sqrt_pathQuadraticVariation (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (f : ℕ → Ω → ℝ) (hf : StronglyAdapted ℱ f) (hi : ∀ k, Integrable (f k) P) (n : ℕ) :
    Integrable (fun z => Real.sqrt (pathQuadraticVariation (fun k => f k z) n)) P := by
  have hm := (measurable_pathQuadraticVariation ℱ f hf n).mono (ℱ.le n) le_rfl
  have hid : Integrable (fun z => |f 0 z| +
      ∑ k ∈ Finset.range n, |f (k + 1) z - f k z|) P :=
    (hi 0).abs.add (integrable_finsetSum _ (fun k _ => ((hi (k + 1)).sub (hi k)).abs))
  apply hid.mono' hm.sqrt.stronglyMeasurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_pathQuadraticVariation_le _ n

theorem integrable_predictable_mul_martingale_increment (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (f : ℕ → Ω → ℝ) (hf : Martingale f ℱ P) (n : ℕ)
    (h : Ω → ℝ) (hh : StronglyMeasurable[ℱ n] h) (hb : ∀ z, ‖h z‖ ≤ 1) :
    Integrable (fun z => h z * (f (n + 1) z - f n z)) P :=
  ((hf.integrable (n + 1)).sub (hf.integrable n)).bdd_mul
    ((hh.measurable.mono (ℱ.le n) le_rfl).stronglyMeasurable.aestronglyMeasurable)
    (Filter.Eventually.of_forall hb)

theorem integral_predictable_mul_martingale_increment (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (f : ℕ → Ω → ℝ) (hf : Martingale f ℱ P) (n : ℕ)
    (h : Ω → ℝ) (hh : StronglyMeasurable[ℱ n] h) (hb : ∀ z, ‖h z‖ ≤ 1) :
    (∫ z, h z * (f (n + 1) z - f n z) ∂P) = 0 := by
  let g := f (n + 1) - f n
  have hgi : Integrable g P := (hf.integrable (n + 1)).sub (hf.integrable n)
  have hprod : Integrable (fun z => h z * g z) P :=
    integrable_predictable_mul_martingale_increment P ℱ f hf n h hh hb
  have hcg : P[g | ℱ n] =ᵐ[P] 0 := by
    have hc := condExp_sub (hf.integrable (n + 1)) (hf.integrable n) (ℱ n)
    have hM := hf.2 n (n + 1) (Nat.le_succ n)
    rw [condExp_of_stronglyMeasurable (ℱ.le n) (hf.stronglyAdapted n) (hf.integrable n)] at hc
    filter_upwards [hc, hM] with z hcz hMz
    simpa only [Pi.sub_apply, hMz, sub_self, Pi.zero_apply] using hcz
  have hcp := condExp_mul_of_stronglyMeasurable_left hh hprod hgi
  simp only [Pi.mul_def] at hcp
  have hz : P[(fun z => h z * g z) | ℱ n] =ᵐ[P] 0 := by
    filter_upwards [hcp, hcg] with z hcz hgz
    simpa only [hgz, mul_zero, Pi.zero_apply] using hcz
  calc
    _ = ∫ z, P[(fun z => h z * g z) | ℱ n] z ∂P := (integral_condExp (ℱ.le n)).symm
    _ = 0 := by simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae hz

theorem martingale_davis_nonnegative (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (f : ℕ → Ω → ℝ) (hf : Martingale f ℱ P)
    (h0 : ∀ z, f 0 z = 1) (hpos : ∀ k z, 0 ≤ f k z) (N : ℕ) :
    (∫ z, pathRunningAbsMaximum (fun k => f k z) N ∂P) ≤
      24 * (∫ z, Real.sqrt (pathQuadraticVariation (fun k => f k z) N) ∂P) := by
  let H := fun k z => f k z /
    Real.sqrt (pathRunningAbsMaximum (fun i => f i z) k ^ 2 + pathQuadraticVariation (fun i => f i z) k)
  have hH (k : ℕ) : StronglyMeasurable[ℱ k] (H k) := by
    have hm := measurable_pathRunningAbsMaximum ℱ f hf.stronglyAdapted k
    have hq := measurable_pathQuadraticVariation ℱ f hf.stronglyAdapted k
    exact ((hf.stronglyAdapted k).measurable.div ((hm.pow_const 2).add hq).sqrt).stronglyMeasurable
  have hHb (k : ℕ) (z : Ω) : ‖H k z‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact path_davis_coefficient_abs_le (fun i => f i z) (h0 z) k
  have hprod (k : ℕ) : Integrable (fun z => H k z * (f (k + 1) z - f k z)) P :=
    integrable_predictable_mul_martingale_increment P ℱ f hf k (H k) (hH k) (hHb k)
  have hzero (k : ℕ) : (∫ z, H k z * (f (k + 1) z - f k z) ∂P) = 0 :=
    integral_predictable_mul_martingale_increment P ℱ f hf k (H k) (hH k) (hHb k)
  have hsum : Integrable (fun z => ∑ k ∈ Finset.range N, H k z * (f (k + 1) z - f k z)) P :=
    integrable_finsetSum _ (fun k _ => hprod k)
  have hsum0 : (∫ z, ∑ k ∈ Finset.range N, H k z * (f (k + 1) z - f k z) ∂P) = 0 := by
    rw [integral_finsetSum _ (fun k _ => hprod k)]
    simp only [hzero, Finset.sum_const_zero]
  have hmax := integrable_pathRunningAbsMaximum P ℱ f hf.stronglyAdapted hf.integrable N
  have hroot := integrable_sqrt_pathQuadraticVariation P ℱ f hf.stronglyAdapted hf.integrable N
  have hpoint (z : Ω) : pathRunningAbsMaximum (fun k => f k z) N ≤
      24 * Real.sqrt (pathQuadraticVariation (fun k => f k z) N) +
        2 * ∑ k ∈ Finset.range N, H k z * (f (k + 1) z - f k z) := by
    have h := path_davis_nonnegative (fun k => f k z) N (h0 z) (fun k _ => hpos k z)
    have he : (∑ k ∈ Finset.range N, H k z * (f (k + 1) z - f k z)) =
        ∑ k ∈ Finset.range N, f k z * (f (k + 1) z - f k z) /
          Real.sqrt (pathRunningAbsMaximum (fun i => f i z) k ^ 2 + pathQuadraticVariation (fun i => f i z) k) := by
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [H]
      ring
    rwa [he]
  have h := integral_mono hmax ((hroot.const_mul 24).add (hsum.const_mul 2)) hpoint
  simp only [Pi.add_apply] at h
  rwa [integral_add (hroot.const_mul 24) (hsum.const_mul 2), integral_const_mul,
    integral_const_mul, hsum0, mul_zero, add_zero] at h

end
end LeanPractice.PathOverlap.Internal
