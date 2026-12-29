module

public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Concentration from independent factors with bounded changes in one factor. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal

public section

theorem integrable_exp_centered_of_bounded {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] {F : A → ℝ}
    (hm : Measurable F) {B : ℝ} (hb : ∀ x, |F x| ≤ B) (t : ℝ) :
    Integrable (fun x => Real.exp (t * (F x - ∫ y, F y ∂μ))) μ := by
  apply (integrable_const (Real.exp (|t| * (B + |∫ y, F y ∂μ|)))).mono'
    (hm.sub_const _ |>.const_mul t |>.exp |>.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    t * (F x - ∫ y, F y ∂μ) ≤ |t * (F x - ∫ y, F y ∂μ)| := le_abs_self _
    _ = |t| * |F x - ∫ y, F y ∂μ| := abs_mul _ _
    _ ≤ |t| * (|F x| + |∫ y, F y ∂μ|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg t)
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hb x) le_rfl) (abs_nonneg t)

theorem hasSubgaussianMGF_prod_of_bounded_fiber
    {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure D) [IsProbabilityMeasure ν]
    (F : A × D → ℝ) (hm : Measurable F) {B : ℝ} (hb : ∀ x, |F x| ≤ B)
    (C c : ℝ≥0) (hosc : ∀ x x' y, |F (x, y) - F (x', y)| ≤ (C : ℝ))
    (hG : HasSubgaussianMGF
      (fun y => (∫ x, F (x, y) ∂μ) - ∫ y', ∫ x, F (x, y') ∂μ ∂ν) c ν) :
    HasSubgaussianMGF (fun w => F w - ∫ w', F w' ∂μ.prod ν) (C ^ 2 + c) (μ.prod ν) := by
  let G (y : D) := ∫ x, F (x, y) ∂μ
  have hFi : Integrable F (μ.prod ν) := by
    apply (integrable_const B).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using hb w
  have hFE : (∫ w, F w ∂μ.prod ν) = ∫ y, G y ∂ν := integral_prod_symm F hFi
  have hH (y : D) : HasSubgaussianMGF (fun x => F (x, y) - G y) (C ^ 2) μ := by
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
    have hI : ∀ᵐ x ∂μ, F (x, y) ∈ Icc (F (x₀, y) - C) (F (x₀, y) + C) := by
      apply Eventually.of_forall
      intro x
      have h := abs_le.mp (hosc x x₀ y)
      constructor <;> linarith only [h.1, h.2]
    have h := hasSubgaussianMGF_of_mem_Icc
      ((hm.comp (measurable_id.prodMk measurable_const)).aemeasurable) hI
    convert h using 1
    · rfl
    · rw [show F (x₀, y) + (C : ℝ) - (F (x₀, y) - C) = 2 * C by ring]
      simp only [nnnorm_mul, Real.nnnorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        NNReal.nnnorm_eq]
      apply NNReal.eq
      change (C : ℝ) ^ 2 = (2 * (C : ℝ) / 2) ^ 2
      ring
  refine ⟨fun t => integrable_exp_centered_of_bounded (μ.prod ν) hm hb t, ?_⟩
  intro t
  have hEi := integrable_exp_centered_of_bounded (μ.prod ν) hm hb t
  have hGi := hG.integrable_exp_mul t
  have hInner (y : D) :
      (∫ x, Real.exp (t * (F (x, y) - ∫ w, F w ∂μ.prod ν)) ∂μ) ≤
        Real.exp (t * (G y - ∫ y', G y' ∂ν)) * Real.exp ((C : ℝ) ^ 2 * t ^ 2 / 2) := by
    have hfun : (fun x => Real.exp (t * (F (x, y) - ∫ w, F w ∂μ.prod ν))) =
        (fun x => Real.exp (t * (G y - ∫ y', G y' ∂ν)) *
          Real.exp (t * (F (x, y) - G y))) := by
      funext x
      rw [← Real.exp_add, hFE]
      congr 1
      ring
    rw [hfun, integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((hH y).mgf_le t) (Real.exp_pos _).le
  calc
    mgf _ (μ.prod ν) t = ∫ y, ∫ x,
        Real.exp (t * (F (x, y) - ∫ w, F w ∂μ.prod ν)) ∂μ ∂ν :=
      integral_prod_symm _ hEi
    _ ≤ ∫ y, Real.exp (t * (G y - ∫ y', G y' ∂ν)) *
        Real.exp ((C : ℝ) ^ 2 * t ^ 2 / 2) ∂ν :=
      integral_mono hEi.integral_prod_right (hGi.mul_const _) hInner
    _ = mgf (fun y => G y - ∫ y', G y' ∂ν) ν t *
        Real.exp ((C : ℝ) ^ 2 * t ^ 2 / 2) := integral_mul_const _ _
    _ ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) * Real.exp ((C : ℝ) ^ 2 * t ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (hG.mgf_le t) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring

theorem hasSubgaussianMGF_pi_of_bounded_differences
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (C : ℝ≥0) (n : ℕ) (F : (Fin n → A) → ℝ) (hm : Measurable F)
    {B : ℝ} (hb : ∀ x, |F x| ≤ B)
    (hdiff : ∀ (i : Fin n) (x : Fin n → A) (v : A),
      |F (Function.update x i v) - F x| ≤ (C : ℝ)) :
    HasSubgaussianMGF
      (fun x => F x - ∫ y, F y ∂Measure.pi (fun _ : Fin n => μ))
      ((n : ℝ≥0) * C ^ 2) (Measure.pi (fun _ : Fin n => μ)) := by
  induction n with
  | zero =>
    have hE : (∫ y, F y ∂Measure.pi (fun _ : Fin 0 => μ)) = F Fin.elim0 :=
      integral_eq_const (Eventually.of_forall fun y => congrArg F (Subsingleton.elim y Fin.elim0))
    have hzero : (fun x => F x - ∫ y, F y ∂Measure.pi (fun _ : Fin 0 => μ)) =
        fun _ => (0 : ℝ) := by
      funext x
      rw [hE, show x = Fin.elim0 from Subsingleton.elim _ _, sub_self]
    rw [hzero]
    simpa only [Nat.cast_zero, zero_mul] using
      (HasSubgaussianMGF.fun_zero (μ := Measure.pi (fun _ : Fin 0 => μ)))
  | succ n ih =>
    let μn := Measure.pi (fun _ : Fin n => μ)
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => A) 0
    let F' (w : A × (Fin n → A)) := F (Fin.cons w.1 w.2)
    have hE : MeasurePreserving E (Measure.pi (fun _ : Fin (n + 1) => μ)) (μ.prod μn) :=
      measurePreserving_piFinSuccAbove (fun _ => μ) 0
    have hFinv : (fun w : A × (Fin n → A) => E.symm w) = fun w => Fin.cons w.1 w.2 := by
      funext w
      simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero, Equiv.coe_fn_mk, cast_eq]
    have hmF : Measurable F' := by
      have h := hm.comp E.symm.measurable
      simpa only [Function.comp_def, hFinv] using h
    have hbF (w : A × (Fin n → A)) : |F' w| ≤ B := hb _
    have hFi (y : Fin n → A) : Integrable (fun x => F' (x, y)) μ := by
      apply (integrable_const B).mono'
        (hmF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hbF (x, y)
    let G (y : Fin n → A) := ∫ x, F' (x, y) ∂μ
    have hmG : Measurable G := hmF.stronglyMeasurable.integral_prod_left'.measurable
    have hbG (y : Fin n → A) : |G y| ≤ B := by
      have h := norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun x => F' (x, y))
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hbF (x, y))
      simpa only [G, Real.norm_eq_abs, probReal_univ, mul_one] using h
    have hdG (i : Fin n) (y : Fin n → A) (v : A) :
        |G (Function.update y i v) - G y| ≤ (C : ℝ) := by
      change |(∫ x, F' (x, Function.update y i v) ∂μ) - (∫ x, F' (x, y) ∂μ)| ≤ _
      rw [← integral_sub (hFi _) (hFi _)]
      have h := norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun x => F' (x, Function.update y i v) - F' (x, y))
        (Eventually.of_forall fun x => by
          simpa only [F', Fin.cons_update, Real.norm_eq_abs] using hdiff i.succ (Fin.cons x y) v)
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h
    have hG := ih G hmG hbG hdG
    have hosc (x x' : A) (y : Fin n → A) : |F' (x, y) - F' (x', y)| ≤ (C : ℝ) := by
      simpa only [Fin.update_cons_zero] using hdiff 0 (Fin.cons x' y) x
    have hProd := hasSubgaussianMGF_prod_of_bounded_fiber μ μn F' hmF hbF C
      ((n : ℝ≥0) * C ^ 2) hosc hG
    have hEF : (∫ y, F y ∂Measure.pi (fun _ : Fin (n + 1) => μ)) = ∫ w, F' w ∂μ.prod μn := by
      have h := hE.symm.integral_comp' F
      simpa only [Function.comp_def, hFinv] using h.symm
    have hP' : HasSubgaussianMGF (fun w => F' w - ∫ w', F' w' ∂μ.prod μn)
        (C ^ 2 + (n : ℝ≥0) * C ^ 2) (Measure.map E (Measure.pi (fun _ : Fin (n + 1) => μ))) := by
      rw [hE.map_eq]
      exact hProd
    have h := hP'.of_map hE.measurable.aemeasurable
    have heq : (fun x => (F' (E x) - ∫ w, F' w ∂μ.prod μn)) =
        (fun x => F x - ∫ y, F y ∂Measure.pi (fun _ : Fin (n + 1) => μ)) := by
      funext x
      rw [← hEF]
      congr 1
      change F (Fin.cons (E x).1 (E x).2) = F x
      exact congrArg F ((congrFun hFinv (E x)).symm.trans (E.symm_apply_apply x))
    have h' := h.congr (Eventually.of_forall fun x => congrFun heq x)
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using h'

end
end LeanPractice.PathOverlap.Internal
