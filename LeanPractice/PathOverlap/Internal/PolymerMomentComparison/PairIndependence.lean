module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration

/-! Independence of one coordinate pair from a finite product of separated pairs.
The grouping is the finite-block argument used in Birkner's normalized two-path
calculation. This real-valued proof uses Mathlib's AE-measurable finite-set API;
no everywhere-measurable coordinate hypothesis is introduced. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.PolymerMomentComparison
public section

theorem pair_independent_prod {ι J Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : J → Ω → ℝ)
    (hY : ∀ q, AEMeasurable (Y q) P) (hI : iIndepFun Y P)
    (A B : ι → J)
    (hsep : ∀ i j, i ≠ j → A i ≠ A j ∧ A i ≠ B j ∧ B i ≠ A j ∧ B i ≠ B j)
    (i : ι) (s : Finset ι) (hi : i ∉ s) :
    IndepFun (fun z => Y (A i) z * Y (B i) z)
      (fun z => ∏ j ∈ s, Y (A j) z * Y (B j) z) P := by
  classical
  let S : Finset J := {A i, B i}
  let T : Finset J := s.image A ∪ s.image B
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro q hqS hqT
    change q ∈ ({A i, B i} : Finset J) at hqS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqS
    change q ∈ (s.image A ∪ s.image B) at hqT
    rcases Finset.mem_union.mp hqT with hqA | hqB
    · obtain ⟨j, hj, hjq⟩ := Finset.mem_image.mp hqA
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      rcases hqS with hq | hq
      · exact (hsep i j hij).1 (hq.symm.trans hjq.symm)
      · exact (hsep i j hij).2.2.1 (hq.symm.trans hjq.symm)
    · obtain ⟨j, hj, hjq⟩ := Finset.mem_image.mp hqB
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      rcases hqS with hq | hq
      · exact (hsep i j hij).2.1 (hq.symm.trans hjq.symm)
      · exact (hsep i j hij).2.2.2 (hq.symm.trans hjq.symm)
  let F : (↥S → ℝ) → ℝ := fun z =>
    z ⟨A i, by simp [S]⟩ * z ⟨B i, by simp [S]⟩
  let H : (↥T → ℝ) → ℝ := fun z =>
    ∏ j : ↥s,
      z ⟨A j.val, Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem A j.property))⟩ *
      z ⟨B j.val, Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem B j.property))⟩
  have hF : Measurable F := (measurable_pi_apply _).mul (measurable_pi_apply _)
  have hH : Measurable H := by
    exact Finset.measurable_prod _ (fun j _ =>
      (measurable_pi_apply _).mul (measurable_pi_apply _))
  have h := (hI.indepFun_finset₀ S T hdisj hY).comp hF hH
  change IndepFun (fun z => Y (A i) z * Y (B i) z)
    (fun z => ∏ j : ↥s, Y (A j.val) z * Y (B j.val) z) P at h
  have heq : (fun z => ∏ j : ↥s, Y (A j.val) z * Y (B j.val) z) =
      (fun z => ∏ j ∈ s, Y (A j) z * Y (B j) z) := by
    funext z
    exact Finset.prod_coe_sort s (fun j => Y (A j) z * Y (B j) z)
  rw [heq] at h
  exact h

end
end LeanPractice.PathOverlap.Internal.PolymerMomentComparison
