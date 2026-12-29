module

public import LeanPractice.PathOverlap.Internal.CriticalPhase.Resampling
public import LeanPractice.PathOverlap.Internal.CriticalPhase.SingleCrossing
import Mathlib.Tactic.Ring

/-!
# Finite products compared one coordinate at a time

Each term is a product over a finite set, so a coordinate appears at most
once in each term. Shift the inverse temperature on a finite union of sets.
No independence between the different products is needed.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal.CriticalPhase
public section

variable {J K : Type*} [DecidableEq J] [Fintype K]

private theorem sum_prod_update_affine (T : K → Finset J) (D : ℝ) (hD : 0 ≤ D)
    (w : J → ℝ) (hw : ∀ i, 0 ≤ w i) (j : J) :
    ∃ A B : ℝ, 0 ≤ A ∧ ∀ y : ℝ,
      (∑ k, ∏ i ∈ T k, Function.update w j y i) / D = A * y + B := by
  let a (k : K) := if j ∈ T k then ∏ i ∈ (T k).erase j, w i else 0
  let b (k : K) := if j ∈ T k then 0 else ∏ i ∈ T k, w i
  have ha (k : K) : 0 ≤ a k := by
    dsimp [a]
    split
    · exact Finset.prod_nonneg (fun i _ => hw i)
    · exact le_rfl
  refine ⟨(∑ k, a k) / D, (∑ k, b k) / D,
    div_nonneg (Finset.sum_nonneg fun k _ => ha k) hD, ?_⟩
  intro y
  have h (k : K) : (∏ i ∈ T k, Function.update w j y i) = a k * y + b k := by
    by_cases hk : j ∈ T k
    · rw [← Finset.prod_erase_mul _ _ hk, Function.update_self]
      simp only [a, b, ite_eq_left hk, add_zero]
      apply congrArg (· * y)
      exact Finset.prod_congr rfl fun i hi =>
        Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
    · simp only [a, b, ite_eq_right hk, zero_mul, zero_add]
      apply Finset.prod_congr rfl
      intro i hi
      exact Function.update_of_ne (fun (e : i = j) => hk (e ▸ hi)) _ _
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, add_div]
  ring

theorem integral_min_one_sum_prod_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : J → Ω → ℝ) (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hl : ∀ j, IdentDistrib (X j) id P ν)
    (T : K → Finset J) (D : ℝ) (hD : 0 < D)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (es : Integrable (fun x : ℝ => Real.exp (s * x)) ν)
    (et : Integrable (fun x : ℝ => Real.exp (t * x)) ν) :
    (∫ z, min 1 ((∑ k, ∏ i ∈ T k, Real.exp (t * X i z - cgf id ν t)) / D) ∂P) ≤
      ∫ z, min 1 ((∑ k, ∏ i ∈ T k, Real.exp (s * X i z - cgf id ν s)) / D) ∂P := by
  let b (S : Finset J) (i : J) := if i ∈ S then t else s
  let w (S : Finset J) (η : J → ℝ) (i : J) := Real.exp (b S i * η i - cgf id ν (b S i))
  let F (S : Finset J) (η : J → ℝ) := min 1 ((∑ k, ∏ i ∈ T k, w S η i) / D)
  have m (S : Finset J) : Measurable (F S) := by
    have mw (i : J) : Measurable (fun η => w S η i) :=
      (((measurable_pi_apply i).const_mul _).sub_const _).exp
    exact measurable_const.min ((Finset.measurable_sum _ (fun k _ =>
      Finset.measurable_prod (T k) fun i _ => mw i)).div_const _)
  have bound (S : Finset J) (η : J → ℝ) : 0 ≤ F S η ∧ F S η ≤ 1 :=
    ⟨le_min zero_le_one (div_nonneg (Finset.sum_nonneg fun k _ =>
      Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) hD.le), min_le_left _ _⟩
  have step (S : Finset J) (j : J) (hj : j ∉ S) :
      (∫ z, F (insert j S) (fun i => X i z) ∂P) ≤ ∫ z, F S (fun i => X i z) ∂P := by
    apply integral_le_of_update ν P X hm hi hl j _ _ (m _) (m _) (bound _) (bound _)
    intro η
    obtain ⟨A, B, ha, he⟩ := sum_prod_update_affine T D hD.le (w S η)
      (fun i => Real.exp_nonneg _) j
    have hF (U : Finset J) (u : ℝ) (hu : b U j = u)
        (ho : ∀ i, i ≠ j → b U i = b S i) (x : ℝ) :
        F U (Function.update η j x) = min 1 (A * Real.exp (u * x - cgf id ν u) + B) := by
      have hw : w U (Function.update η j x) =
          Function.update (w S η) j (Real.exp (u * x - cgf id ν u)) := by
        funext i
        by_cases h : i = j
        · subst i
          simp only [w, hu, Function.update_self]
        · simp only [w, Function.update_of_ne h, ho i h]
      unfold F
      rw [hw, he]
    have ht := hF (insert j S) t (by simp only [b, Finset.mem_insert_self, ite_true])
      (by intro i hij; simp only [b, Finset.mem_insert, hij, false_or])
    have h₀ := hF S s (by simp only [b, ite_eq_right hj]) (fun _ _ => rfl)
    simp_rw [ht, h₀]
    exact integral_min_one_affine_exponential_le ν hs hst es et A B ha
  have all (S : Finset J) :
      (∫ z, F S (fun i => X i z) ∂P) ≤ ∫ z, F ∅ (fun i => X i z) ∂P := by
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | @insert j S hj ih => exact (step S j hj).trans ih
  let U := Finset.univ.biUnion T
  have hu (η : J → ℝ) :
      (∑ k, ∏ i ∈ T k, w U η i) = ∑ k, ∏ i ∈ T k, Real.exp (t * η i - cgf id ν t) := by
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.prod_congr rfl
    intro i hi
    have hi' : i ∈ U := Finset.mem_biUnion.mpr ⟨k, hk, hi⟩
    simp only [w, b, ite_eq_left hi']
  have h := all U
  unfold F at h
  simp_rw [hu] at h
  simpa only [w, b, Finset.notMem_empty, ite_false] using h

end
end LeanPractice.PathOverlap.Internal.CriticalPhase
