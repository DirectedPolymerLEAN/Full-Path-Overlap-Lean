module

public import LeanPractice.PathOverlap.Internal.ConditionalOverlapWeight
public import LeanPractice.PathOverlap.Internal.SingleSiteVisitProbability
public import LeanPractice.PathOverlap.Internal.FiniteAffineWeights
import Mathlib.Tactic.Ring

/-! The two positive affine denominators in the weighted one-site formula. -/

open MeasureTheory Set
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal
public section

theorem weightedPathProbability_one_site_formula {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (s : WalkSteps d N)
    (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) :
    let kp : ℕ+ := ⟨k, Nat.lt_of_lt_of_le Nat.zero_lt_one hk.1⟩
    let x := walkPositionAt hd s k hk.2
    ∃ C : ℝ, 0 < C ∧ ∃ α ∈ Icc (0 : ℝ) 1, ∃ c ∈ Icc (0 : ℝ) 1,
      ∀ u : ℝ,
        weightedPathProbability hd β (Function.update η (kp, x) u)
          i j hi hij hj a δ s =
            C * oneVariableWeight a α c (Real.exp ((β : ℝ) * u)) ∧
        polymerVisitProbability hd β (Function.update η (kp, x) u) k hk x =
          oneVariableVisit α (Real.exp ((β : ℝ) * u)) := by
  intro kp x
  let : NeZero d := ⟨hd.ne'⟩
  let H (t : WalkSteps d N) := walkPositionAt hd t k hk.2 = x
  let W (u : ℝ) (t : WalkSteps d N) :=
    polymerPathWeight hd β (Function.update η (kp, x) u) t
  let R (t : WalkSteps d N) := pathIntervalOverlap hd s t i j hi hij hj
  let b (t : WalkSteps d N) := R t + δ
  let Z (u : ℝ) := ∑ t, W u t
  let B (u : ℝ) := ∑ t, W u t * b t
  let α : ℝ := (∑ t, if H t then W 0 t else 0) / Z 0
  let c : ℝ := (∑ t, if H t then W 0 t * b t else 0) / B 0
  have hW (u : ℝ) (t : WalkSteps d N) : 0 < W u t := polymerPathWeight_pos hd β _ t
  have hb (t : WalkSteps d N) : 0 < b t :=
    add_pos_of_nonneg_of_pos (pathIntervalOverlap_nonneg hd s t i j hi hij hj) hδ
  have hZ (u : ℝ) : 0 < Z u := finite_positive_sum_pos (hW u)
  have hB (u : ℝ) : 0 < B u :=
    finite_positive_sum_pos (fun t => mul_pos (hW u t) (hb t))
  have hα : α ∈ Icc (0 : ℝ) 1 := finite_restricted_ratio_mem H (hW 0)
  have hc : c ∈ Icc (0 : ℝ) 1 :=
    finite_restricted_ratio_mem H (fun t => mul_pos (hW 0 t) (hb t))
  have hupdate (u : ℝ) (t : WalkSteps d N) :
      W u t = (if H t then Real.exp ((β : ℝ) * u) else 1) * W 0 t :=
    polymerPathWeight_update_site hd β η k hk x u t
  have hZeq (u : ℝ) : Z u = Z 0 * (1 - α + α * Real.exp ((β : ℝ) * u)) := by
    calc
      (∑ t, W u t) = ∑ t, (if H t then Real.exp ((β : ℝ) * u) else 1) * W 0 t :=
        Finset.sum_congr rfl (fun t _ => hupdate u t)
      _ = _ := finite_affine_sum H (hW 0) _
  have hBeq (u : ℝ) : B u = B 0 * (1 - c + c * Real.exp ((β : ℝ) * u)) := by
    calc
      (∑ t, W u t * b t) =
          ∑ t, (if H t then Real.exp ((β : ℝ) * u) else 1) * (W 0 t * b t) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [hupdate u t, mul_assoc]
      _ = _ := finite_affine_sum H (fun t => mul_pos (hW 0 t) (hb t)) _
  have hreg (u : ℝ) :
      conditionalOverlap hd β (Function.update η (kp, x) u) i j hi hij hj s + δ =
        B u / Z u := by
    rw [conditionalOverlap_eq_path_average]
    exact finite_ratio_regularization (hW u) R δ
  have hαeq : polymerVisitProbability hd β (Function.update η (kp, x) 0) k hk x = α :=
    polymerVisitProbability_eq_weight_ratio hd β _ k hk x
  let C : ℝ := W 0 s / ((Z 0) ^ (1 - a) * (B 0) ^ a)
  have hC : 0 < C := div_pos (hW 0 s)
    (mul_pos (Real.rpow_pos_of_pos (hZ 0) _) (Real.rpow_pos_of_pos (hB 0) _))
  refine ⟨C, hC, α, hα, c, hc, ?_⟩
  intro u
  constructor
  · unfold weightedPathProbability conditionalOverlapWeight
    rw [hreg]
    change (W u s / Z u) * (B u / Z u) ^ (-a) = _
    rw [probability_weight_factor (hZ u) (hB u), hupdate, ite_eq_left (show H s from rfl),
      hZeq, hBeq]
    rw [mul_comm (Real.exp _)]
    exact affine_probability_weight_factor (hZ 0) (hB 0) (Real.exp_pos _) hα hc
  · rw [polymerVisitProbability_update_site, hαeq]
    rfl

end
end LeanPractice.PathOverlap.Internal
