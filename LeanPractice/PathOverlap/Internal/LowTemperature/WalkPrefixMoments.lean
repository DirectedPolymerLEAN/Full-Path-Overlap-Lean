module

public import LeanPractice.PathOverlap.Internal.LowTemperature.WalkCoordinateMoments
public import LeanPractice.PathOverlap.Internal.PathConcatenation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! Uniform finite-prefix averages for the existing signed-direction walk.

The literal prefix uses `Fin.castLE`; no new walk law or normalization is defined.
The finite append equivalence sums out the unused increments. The coordinate
bound then applies the already certified endpoint bound at the physical prefix
length, including zero. The finite-product argument follows the existing
PathConcatenation and StraddlingAverages implementations, with an isolated API
that does not import the constrained pinning or private reference-walk models.
-/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem walkPositionAt_eq_prefix_endpoint {d N m : ℕ} (hd : 0 < d)
    (hm : m ≤ N) (s : WalkSteps d N) :
    walkPositionAt hd s m hm =
      walkPositionAt hd (fun i => s (Fin.castLE hm i)) m le_rfl := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hm
  change walkPositionAt hd s m hm =
    walkPositionAt hd (fun i => s (Fin.castAdd K i)) m le_rfl
  simpa only [Fin.append_castAdd_natAdd] using
    walkPositionAt_append_left hd (fun i => s (Fin.castAdd K i))
      (fun i => s (Fin.natAdd m i)) m le_rfl

theorem finite_walk_prefix_average_eq {d N m : ℕ} (hd : 0 < d)
    (hm : m ≤ N) (F : WalkSteps d m → ℝ) :
    (∑ s : WalkSteps d N, F (fun i => s (Fin.castLE hm i))) /
        (2 * (d : ℝ)) ^ N =
      (∑ a : WalkSteps d m, F a) / (2 * (d : ℝ)) ^ m := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hm
  change (∑ s : WalkSteps d (m + K), F (fun i => s (Fin.castAdd K i))) /
    (2 * (d : ℝ)) ^ (m + K) = _
  let e : WalkSteps d m × WalkSteps d K ≃ WalkSteps d (m + K) := Fin.appendEquiv m K
  have hs : (∑ s : WalkSteps d (m + K), F (fun i => s (Fin.castAdd K i))) =
      (2 * (d : ℝ)) ^ K * ∑ a : WalkSteps d m, F a := by
    calc
      _ = ∑ p : WalkSteps d m × WalkSteps d K,
          F (fun i => (e p) (Fin.castAdd K i)) := (e.sum_comp _).symm
      _ = ∑ a : WalkSteps d m, ∑ _b : WalkSteps d K, F a := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        change F (fun i => (Fin.append a b) (Fin.castAdd K i)) = F a
        simp only [Fin.append_left]
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_walkSteps]
        rw [Finset.mul_sum]
  have hD : 2 * (d : ℝ) ≠ 0 :=
    (mul_pos (by norm_num) (Nat.cast_pos.mpr hd)).ne'
  rw [hs, pow_add, mul_comm ((2 * (d : ℝ)) ^ m)]
  exact mul_div_mul_left _ _ (pow_ne_zero K hD)

theorem finite_walk_prefix_coordinate_mgf_le {d N m : ℕ} (hd : 0 < d)
    (hm : m ≤ N) (i : Fin d) (t : ℝ) :
    (∑ s : WalkSteps d N,
      Real.exp (t * (walkPositionAt hd s m hm i : ℝ))) /
        (2 * (d : ℝ)) ^ N ≤ Real.exp ((m : ℝ) * t ^ 2 / 2) := by
  calc
    _ = (∑ s : WalkSteps d N,
          Real.exp (t * (walkPositionAt hd
            (fun j => s (Fin.castLE hm j)) m le_rfl i : ℝ))) /
        (2 * (d : ℝ)) ^ N := by
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      rw [walkPositionAt_eq_prefix_endpoint hd hm s]
    _ = (∑ a : WalkSteps d m,
          Real.exp (t * (walkPositionAt hd a m le_rfl i : ℝ))) /
        (2 * (d : ℝ)) ^ m :=
      finite_walk_prefix_average_eq hd hm
        (fun a : WalkSteps d m => Real.exp (t * (walkPositionAt hd a m le_rfl i : ℝ)))
    _ ≤ _ := finite_walk_coordinate_mgf_le hd i t

end
end LeanPractice.PathOverlap.Internal.LowTemperature
