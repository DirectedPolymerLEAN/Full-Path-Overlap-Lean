module

public import LeanPractice.PathOverlap.Internal.RenewalDecay.GapMoment
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! Fractional moments of the actual first-m gap sum under a finite iid law. -/

open scoped BigOperators Classical ENNReal
open MeasureTheory

namespace LeanPractice.PathOverlap.Internal.RenewalDecay
public section

/-- Sum the coordinates with index below m. For m ≤ N these are the first m gaps;
for m > N this sums all N available gaps. -/
@[expose] noncomputable def gapPrefixSum {N : ℕ}
    (r : Fin N → ℕ+) (m : ℕ) : ℕ :=
  ∑ j : Fin N, if j.val < m then (r j : ℕ) else 0

theorem gap_prefix_sum_cast {N : ℕ} (r : Fin N → ℕ+) (m : ℕ) :
    (gapPrefixSum r m : ℝ) =
      ∑ j : Fin N, if j.val < m then (r j : ℝ) else 0 := by
  simp only [gapPrefixSum, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]

theorem finite_rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ q ≤ ∑ i ∈ s, (f i) ^ q := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => intro _; simp only [Finset.sum_empty, Real.zero_rpow hq0.ne', le_refl]
  | @insert i s hi ih =>
    intro hf
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hfs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact (Real.rpow_add_le_add_rpow (hf i (Finset.mem_insert_self _ _))
      (Finset.sum_nonneg hfs) hq0.le hq1).trans (add_le_add le_rfl (ih hfs))

theorem gap_prefix_power_le {N : ℕ} (r : Fin N → ℕ+) (m : ℕ)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (gapPrefixSum r m : ℝ) ^ q ≤
      ∑ j : Fin N, if j.val < m then (r j : ℝ) ^ q else 0 := by
  rw [gap_prefix_sum_cast]
  have hs := finite_rpow_sum_le Finset.univ
    (fun j : Fin N => if j.val < m then (r j : ℝ) else 0) q hq0 hq1
    (by intro j _; split_ifs <;> positivity)
  apply hs.trans_eq
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < m
  · simp only [hj, ite_true]
  · simp only [hj, ite_false, Real.zero_rpow hq0.ne']

theorem coordinate_gap_power_integrable (K : PMF ℕ+) (q : ℝ) (N : ℕ) :
    letI : MeasurableSpace ℕ+ := ⊤
    Integrable (fun n : ℕ+ => (n : ℝ) ^ q) K.toMeasure →
    ∀ j : Fin N,
      Integrable (fun r : Fin N → ℕ+ => (r j : ℝ) ^ q)
        (Measure.pi (fun _ : Fin N => K.toMeasure)) := by
  let : MeasurableSpace ℕ+ := ⊤
  intro hi j
  have hp := measurePreserving_eval (μ := fun _ : Fin N => K.toMeasure) j
  exact hp.integrable_comp_of_integrable hi

theorem coordinate_gap_power_integral (K : PMF ℕ+) (q : ℝ) (N : ℕ)
    (j : Fin N) :
    letI : MeasurableSpace ℕ+ := ⊤
    Integrable (fun n : ℕ+ => (n : ℝ) ^ q) K.toMeasure →
    (∫ r : Fin N → ℕ+, (r j : ℝ) ^ q
      ∂Measure.pi (fun _ : Fin N => K.toMeasure)) =
        ∫ n : ℕ+, (n : ℝ) ^ q ∂K.toMeasure := by
  let : MeasurableSpace ℕ+ := ⊤
  intro hi
  have hp := measurePreserving_eval (μ := fun _ : Fin N => K.toMeasure) j
  have hmeas : AEStronglyMeasurable (fun n : ℕ+ => (n : ℝ) ^ q)
      (Measure.map (Function.eval j) (Measure.pi (fun _ : Fin N => K.toMeasure))) := by
    rw [hp.map_eq]
    exact hi.aestronglyMeasurable
  have he := integral_map hp.measurable.aemeasurable hmeas
  rw [hp.map_eq] at he
  exact he.symm

theorem prefix_filter_card_le (N m : ℕ) :
    (Finset.univ.filter (fun j : Fin N => j.val < m)).card ≤ m := by
  let s := Finset.univ.filter (fun j : Fin N => j.val < m)
  have hsub : s.image Fin.val ⊆ Finset.range m := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  calc
    s.card = (s.image Fin.val).card :=
      (Finset.card_image_of_injective s Fin.val_injective).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card hsub
    _ = m := Finset.card_range m

theorem gap_prefix_fractional_moment (K : PMF ℕ+) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (N m : ℕ) :
    letI : MeasurableSpace ℕ+ := ⊤
    Integrable (fun n : ℕ+ => (n : ℝ) ^ q) K.toMeasure →
      Integrable (fun r : Fin N → ℕ+ => (gapPrefixSum r m : ℝ) ^ q)
        (Measure.pi (fun _ : Fin N => K.toMeasure)) ∧
      (∫ r : Fin N → ℕ+, (gapPrefixSum r m : ℝ) ^ q
          ∂Measure.pi (fun _ : Fin N => K.toMeasure)) ≤
        (m : ℝ) * (∫ n : ℕ+, (n : ℝ) ^ q ∂K.toMeasure) := by
  let : MeasurableSpace ℕ+ := ⊤
  intro hi
  let μ := Measure.pi (fun _ : Fin N => K.toMeasure)
  let s := Finset.univ.filter (fun j : Fin N => j.val < m)
  let F (r : Fin N → ℕ+) := (gapPrefixSum r m : ℝ) ^ q
  let G (r : Fin N → ℕ+) := ∑ j ∈ s, (r j : ℝ) ^ q
  have hcoord (j : Fin N) : Integrable (fun r : Fin N → ℕ+ => (r j : ℝ) ^ q) μ :=
    coordinate_gap_power_integrable K q N hi j
  have hcoordint (j : Fin N) :
      (∫ r : Fin N → ℕ+, (r j : ℝ) ^ q ∂μ) =
        ∫ n : ℕ+, (n : ℝ) ^ q ∂K.toMeasure :=
    coordinate_gap_power_integral K q N j hi
  have hG : Integrable G μ := integrable_finsetSum s (fun j _ => hcoord j)
  have hFG (r : Fin N → ℕ+) : F r ≤ G r := by
    simpa only [G, s, Finset.sum_filter] using gap_prefix_power_le r m q hq0 hq1
  have hF : Integrable F μ := hG.mono'
    (measurable_of_countable _).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun r => by
      simpa only [F, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) q)] using hFG r))
  refine ⟨hF, ?_⟩
  calc
    (∫ r, F r ∂μ) ≤ ∫ r, G r ∂μ := integral_mono hF hG hFG
    _ = (s.card : ℝ) * (∫ n : ℕ+, (n : ℝ) ^ q ∂K.toMeasure) := by
      rw [show G = fun r => ∑ j ∈ s, (r j : ℝ) ^ q from rfl,
        integral_finsetSum s (fun j _ => hcoord j)]
      simp only [hcoordint, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) * (∫ n : ℕ+, (n : ℝ) ^ q ∂K.toMeasure) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast prefix_filter_card_le N m
      · exact integral_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) q)

end
end LeanPractice.PathOverlap.Internal.RenewalDecay
