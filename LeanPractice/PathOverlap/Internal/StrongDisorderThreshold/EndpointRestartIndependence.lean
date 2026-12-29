module

public import LeanPractice.PathOverlap.Internal.IidEnvironment
import Mathlib.Tactic

/-! Independence of events determined by disjoint coordinate sets.

The proof uses the already certified iid resampling identity. It rewrites the
resampled intersection as a rectangle under the product probability measure.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace LeanPractice.PathOverlap.Internal
public section

theorem measure_inter_of_coordinate_locality {Ω J : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : J → Ω → ℝ)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P) (S : Set J)
    (A B : Set (J → ℝ)) (hma : MeasurableSet A) (hmb : MeasurableSet B)
    (hA : ∀ η ζ : J → ℝ, (∀ j, j ∉ S → η j = ζ j) → (η ∈ A ↔ ζ ∈ A))
    (hB : ∀ η ζ : J → ℝ, (∀ j, j ∈ S → η j = ζ j) → (η ∈ B ↔ ζ ∈ B)) :
    P {z | (fun j => X j z) ∈ A ∩ B} =
      P {z | (fun j => X j z) ∈ A} * P {z | (fun j => X j z) ∈ B} := by
  classical
  have hr : {w : Ω × Ω | (fun j => refresh S X j w) ∈ A ∩ B} =
      {z | (fun j => X j z) ∈ A} ×ˢ {z | (fun j => X j z) ∈ B} := by
    ext w
    exact and_congr
      (hA _ _ (fun j hj => by simp only [refresh, ite_eq_right hj]))
      (hB _ _ (fun j hj => by simp only [refresh, ite_eq_left hj]))
  calc
    _ = (P.prod P) {w | (fun j => refresh S X j w) ∈ A ∩ B} :=
      (identDistrib_refresh S hm hi).measure_mem_eq (hma.inter hmb)
    _ = _ := by rw [hr, Measure.prod_prod]

end
end LeanPractice.PathOverlap.Internal
