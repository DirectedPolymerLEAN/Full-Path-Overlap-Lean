module

public import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Tactic.Linarith

/-! Finite sums, bounds and measurability for visit probabilities and interval overlaps. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal
public section
universe u

theorem sum_finite_fiber_weight_mul {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (p : ι → ℝ) (g : ι → κ) (h : κ → ℝ) :
    (∑ x ∈ Finset.univ.image g, (∑ i, if g i = x then p i else 0) * h x) =
      ∑ i, p i * h (g i) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ x ∈ Finset.univ.image g, (if g i = x then p i else 0) * h x) =
        ∑ x ∈ Finset.univ.image g, if g i = x then p i * h x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp only [zero_mul]
    _ = p i * h (g i) := Finset.sum_ite_eq_of_mem _ _ _
      (Finset.mem_image_of_mem g (Finset.mem_univ i))

theorem sum_polymerVisitProbability_mul {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N)
    (f : LatticeSite d → ℝ) :
    (∑ x ∈ Finset.univ.image (fun s : WalkSteps d N => walkPositionAt hd s k hk.2),
      polymerVisitProbability hd β η k hk x * f x) =
      ∑ s : WalkSteps d N, polymerPathProbability hd β η N s * f (walkPositionAt hd s k hk.2) :=
  sum_finite_fiber_weight_mul _ _ _

theorem sum_polymerVisitProbability {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) :
    (∑ x ∈ Finset.univ.image (fun s : WalkSteps d N => walkPositionAt hd s k hk.2),
      polymerVisitProbability hd β η k hk x) = 1 := by
  have h := sum_polymerVisitProbability_mul hd β η k hk (fun _ => 1)
  simpa only [mul_one, sum_polymerPathProbability] using h

theorem polymerVisitProbability_nonneg {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) (x : LatticeSite d) :
    0 ≤ polymerVisitProbability hd β η k hk x := by
  apply Finset.sum_nonneg
  intro s _
  split_ifs
  · exact (polymerPathProbability_pos hd β η s).le
  · rfl

theorem polymerVisitProbability_le_one {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) (x : LatticeSite d) :
    polymerVisitProbability hd β η k hk x ≤ 1 := by
  rw [← sum_polymerPathProbability hd β η N]
  apply Finset.sum_le_sum
  intro s _
  split_ifs
  · rfl
  · exact (polymerPathProbability_pos hd β η s).le

theorem sum_sq_polymerVisitProbability {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) :
    (∑ x ∈ Finset.univ.image (fun s : WalkSteps d N => walkPositionAt hd s k hk.2),
      (polymerVisitProbability hd β η k hk x) ^ 2) =
      ∑ s : WalkSteps d N, polymerPathProbability hd β η N s *
        polymerVisitProbability hd β η k hk (walkPositionAt hd s k hk.2) := by
  simpa only [pow_two] using
    sum_polymerVisitProbability_mul hd β η k hk (polymerVisitProbability hd β η k hk)

theorem conditionalOverlap_nonneg {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (s : WalkSteps d N) : 0 ≤ conditionalOverlap hd β η a b ha hab hb s :=
  div_nonneg (Finset.sum_nonneg (fun _k _ => polymerVisitProbability_nonneg hd β η _ _ _))
    (Nat.cast_nonneg _)

theorem conditionalOverlap_le_one {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (s : WalkSteps d N) : conditionalOverlap hd β η a b ha hab hb s ≤ 1 := by
  have hc : 0 < ((Finset.Icc a b).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_Icc.mpr hab))
  apply (div_le_one hc).2
  calc
    _ ≤ ∑ _ : ↥(Finset.Icc a b), (1 : ℝ) :=
      Finset.sum_le_sum (fun k _ => polymerVisitProbability_le_one hd β η _ _ _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]

theorem expectedIntervalOverlap_nonneg {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    0 ≤ expectedIntervalOverlap hd β η a b ha hab hb :=
  div_nonneg (Finset.sum_nonneg (fun _k _ => Finset.sum_nonneg (fun _x _ => sq_nonneg _)))
    (Nat.cast_nonneg _)

theorem expectedIntervalOverlap_le_one {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    expectedIntervalOverlap hd β η a b ha hab hb ≤ 1 := by
  have hc : 0 < ((Finset.Icc a b).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_Icc.mpr hab))
  apply (div_le_one hc).2
  calc
    _ ≤ ∑ _ : ↥(Finset.Icc a b), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ ≤ ∑ x ∈ Finset.univ.image (fun s : WalkSteps d N =>
            walkPositionAt hd s k.val ((Finset.mem_Icc.mp k.property).2.trans hb)),
            polymerVisitProbability hd β η k.val
              ⟨ha.trans (Finset.mem_Icc.mp k.property).1,
                (Finset.mem_Icc.mp k.property).2.trans hb⟩ x := by
          apply Finset.sum_le_sum
          intro x _
          rw [pow_two]
          exact mul_le_of_le_one_right (polymerVisitProbability_nonneg hd β η _ _ _)
            (polymerVisitProbability_le_one hd β η _ _ _)
        _ = 1 := sum_polymerVisitProbability hd β η _ _
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]

theorem measurable_polymerVisitProbability {Ω : Type u} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0 < d) (β : ℝ≥0) {X : (ℕ+ × LatticeSite d) → Ω → ℝ}
    (hm : ∀ j, Measurable (X j)) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) (x : LatticeSite d) :
    Measurable (fun z => polymerVisitProbability hd β (fun j => X j z) k hk x) := by
  apply Finset.measurable_sum
  intro s _
  split_ifs
  · exact measurable_polymerPathProbability hd β hm s
  · exact measurable_const

theorem measurable_conditionalOverlap {Ω : Type u} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0 < d) (β : ℝ≥0) {X : (ℕ+ × LatticeSite d) → Ω → ℝ}
    (hm : ∀ j, Measurable (X j)) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (s : WalkSteps d N) :
    Measurable (fun z => conditionalOverlap hd β (fun j => X j z) a b ha hab hb s) :=
  (Finset.measurable_sum _ (fun _k _ => measurable_polymerVisitProbability hd β hm _ _ _)).div_const _

theorem measurable_expectedIntervalOverlap {Ω : Type u} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0 < d) (β : ℝ≥0) {X : (ℕ+ × LatticeSite d) → Ω → ℝ}
    (hm : ∀ j, Measurable (X j)) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    Measurable (fun z => expectedIntervalOverlap hd β (fun j => X j z) a b ha hab hb) :=
  (Finset.measurable_sum _ (fun _k _ => Finset.measurable_sum _ (fun x _ =>
    (measurable_polymerVisitProbability hd β hm _ _ x).pow_const 2))).div_const _

end
end LeanPractice.PathOverlap.Internal
