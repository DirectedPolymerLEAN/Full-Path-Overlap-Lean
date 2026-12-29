module

public import LeanPractice.PathOverlap.Internal.RenewalComparison.CountCombinatorics
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual finite-product expectations of positive-gap renewal counts. -/

open scoped BigOperators Classical ENNReal
open MeasureTheory Filter

namespace LeanPractice.PathOverlap.Internal.RenewalComparison
public section

@[expose] noncomputable def finite_count_transform
    (K : PMF ℕ+) (a : ℝ) (M h : ℕ) : ℝ :=
  letI : MeasurableSpace ℕ+ := ⊤
  ∫ r : Fin M → ℕ+, Real.exp (-a * (finite_gap_count r h : ℝ))
    ∂Measure.pi (fun _ : Fin M => K.toMeasure)

theorem finite_count_penalty_bound {M : ℕ} (a : ℝ) (r : Fin M → ℕ+) (h : ℕ) :
    ‖Real.exp (-a * (finite_gap_count r h : ℝ))‖ ≤ Real.exp (|a| * M) := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hc : (finite_gap_count r h : ℝ) ≤ M :=
    Nat.cast_le.mpr (finite_gap_count_le r h)
  exact (mul_le_mul_of_nonneg_right (neg_le_abs a) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hc (abs_nonneg a))

theorem finite_count_integrable (K : PMF ℕ+) (a : ℝ) (M h : ℕ) :
    letI : MeasurableSpace ℕ+ := ⊤
    Integrable (fun r : Fin M → ℕ+ => Real.exp (-a * (finite_gap_count r h : ℝ)))
      (Measure.pi (fun _ : Fin M => K.toMeasure)) := by
  let : MeasurableSpace ℕ+ := ⊤
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
    (Real.exp (|a| * M))
  exact Eventually.of_forall (fun r => finite_count_penalty_bound a r h)

theorem finite_count_transform_zero_horizon (K : PMF ℕ+) (a : ℝ) (M : ℕ) :
    finite_count_transform K a M 0 = 1 := by
  simp [finite_count_transform, finite_gap_count_zero_horizon]

theorem finite_count_transform_empty (K : PMF ℕ+) (a : ℝ) (h : ℕ) :
    finite_count_transform K a 0 h = 1 := by
  simp [finite_count_transform, finite_gap_count_empty]

theorem finite_count_transform_nonneg (K : PMF ℕ+) (a : ℝ) (M h : ℕ) :
    0 ≤ finite_count_transform K a M h := by
  unfold finite_count_transform
  exact integral_nonneg (fun _ => (Real.exp_pos _).le)

theorem finite_count_transform_le_one (K : PMF ℕ+) (a : ℝ) (ha : 0 ≤ a)
    (M h : ℕ) : finite_count_transform K a M h ≤ 1 := by
  let : MeasurableSpace ℕ+ := ⊤
  unfold finite_count_transform
  calc
    _ ≤ ∫ _ : Fin M → ℕ+, (1 : ℝ)
        ∂Measure.pi (fun _ : Fin M => K.toMeasure) := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall (fun _ => (Real.exp_pos _).le)
      · exact integrable_const _
      · exact Eventually.of_forall (fun _ => Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (Nat.cast_nonneg _)))
    _ = 1 := by simp

theorem finite_count_transform_antitone_horizon (K : PMF ℕ+) (a : ℝ)
    (ha : 0 ≤ a) (M : ℕ) : Antitone (finite_count_transform K a M) := by
  let : MeasurableSpace ℕ+ := ⊤
  intro h h' hh
  apply integral_mono (finite_count_integrable K a M h')
    (finite_count_integrable K a M h)
  intro r
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Nat.cast_le.mpr (finite_gap_count_mono r hh)) (neg_nonpos.mpr ha))

-- The coordinate split follows the existing local `ProductConcentration.lean`
-- proof's use of Mathlib's `piFinSuccAbove`. The count and expectation identities
-- for positive gaps are proved below.
theorem finite_count_transform_succ (K : PMF ℕ+) (a : ℝ) (M h : ℕ) :
    finite_count_transform K a (M + 1) h =
      ∑' x : ℕ+, (K x).toReal *
        (if (x : ℕ) ≤ h then Real.exp (-a) * finite_count_transform K a M (h - (x : ℕ))
        else 1) := by
  let : MeasurableSpace ℕ+ := ⊤
  let μM := Measure.pi (fun _ : Fin M => K.toMeasure)
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => ℕ+) 0
  let F (r : Fin (M + 1) → ℕ+) := Real.exp (-a * (finite_gap_count r h : ℝ))
  let G (w : ℕ+ × (Fin M → ℕ+)) := F (Fin.cons w.1 w.2)
  have hE : MeasurePreserving E (Measure.pi (fun _ : Fin (M + 1) => K.toMeasure))
      (K.toMeasure.prod μM) :=
    measurePreserving_piFinSuccAbove (fun _ => K.toMeasure) 0
  have hFinv : (fun w : ℕ+ × (Fin M → ℕ+) => E.symm w) =
      fun w => Fin.cons w.1 w.2 := by
    funext w
    simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero, Equiv.coe_fn_mk, cast_eq]
  have hGi : Integrable G (K.toMeasure.prod μM) := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      (Real.exp (|a| * (M + 1 : ℕ)))
    exact Eventually.of_forall
      (fun w => finite_count_penalty_bound a (Fin.cons w.1 w.2) h)
  have hinner (x : ℕ+) :
      (∫ r : Fin M → ℕ+, G (x, r) ∂μM) =
        if (x : ℕ) ≤ h then Real.exp (-a) * finite_count_transform K a M (h - (x : ℕ))
        else 1 := by
    dsimp only [G, F]
    by_cases hx : (x : ℕ) ≤ h
    · simp only [finite_gap_count_cons, hx, ite_true, Nat.cast_add, Nat.cast_one,
        mul_add, mul_one, Real.exp_add]
      rw [integral_const_mul]
      rfl
    · simp only [finite_gap_count_cons, hx, ite_false, Nat.cast_zero, mul_zero,
        Real.exp_zero]
      simp [μM]
  calc
    finite_count_transform K a (M + 1) h =
        ∫ w : ℕ+ × (Fin M → ℕ+), F (E.symm w) ∂K.toMeasure.prod μM := by
      have he := hE.integral_comp' (fun w => F (E.symm w))
      change (∫ r : Fin (M + 1) → ℕ+, F r
        ∂Measure.pi (fun _ : Fin (M + 1) => K.toMeasure)) = _
      simpa only [MeasurableEquiv.symm_apply_apply] using he
    _ = ∫ x : ℕ+, ∫ r : Fin M → ℕ+, G (x, r) ∂μM ∂K.toMeasure := by
      have hfun : (fun w : ℕ+ × (Fin M → ℕ+) => F (E.symm w)) = G := by
        funext w
        exact congrArg F (congrFun hFinv w)
      rw [hfun]
      exact integral_prod G hGi
    _ = ∑' x : ℕ+, (K x).toReal * (∫ r : Fin M → ℕ+, G (x, r) ∂μM) := by
      simpa only [smul_eq_mul] using
        K.integral_eq_tsum _ hGi.integral_prod_left
    _ = _ := tsum_congr (fun x => congrArg (fun y => (K x).toReal * y) (hinner x))

theorem finite_count_transform_prefix_consistency (K : PMF ℕ+) (a : ℝ) :
    ∀ (h M : ℕ), h ≤ M →
      finite_count_transform K a M h = finite_count_transform K a h h := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro M hhM
    cases h with
    | zero => rw [finite_count_transform_zero_horizon, finite_count_transform_zero_horizon]
    | succ h =>
      cases M with
      | zero => omega
      | succ M =>
        rw [finite_count_transform_succ, finite_count_transform_succ]
        apply tsum_congr
        intro x
        by_cases hx : (x : ℕ) ≤ h + 1
        · simp only [hx, ite_true]
          have hp := x.pos
          have hlt : h + 1 - (x : ℕ) < h + 1 := by omega
          have hM : h + 1 - (x : ℕ) ≤ M := by omega
          have hh : h + 1 - (x : ℕ) ≤ h := by omega
          rw [ih _ hlt M hM, ih _ hlt h hh]
        · simp only [hx, ite_false]

end
end LeanPractice.PathOverlap.Internal.RenewalComparison
