module

public import LeanPractice.PathOverlap.Internal.FinitePolymerOverlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A physical-time site replacement, without any assumption on a disorder law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal
public section

theorem polymerVisitProbability_eq_weight_ratio {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) (x : LatticeSite d) :
    polymerVisitProbability hd β η k hk x =
      (∑ s : WalkSteps d N, if walkPositionAt hd s k hk.2 = x
        then polymerPathWeight hd β η s else 0) /
      ∑ s : WalkSteps d N, polymerPathWeight hd β η s := by
  unfold polymerVisitProbability polymerPathProbability
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp only [zero_div]

theorem polymerPathWeight_update_site {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N)
    (x : LatticeSite d) (u : ℝ) (s : WalkSteps d N) :
    let kp : ℕ+ := ⟨k, Nat.lt_of_lt_of_le Nat.zero_lt_one hk.1⟩
    polymerPathWeight hd β (Function.update η (kp, x) u) s =
      (if walkPositionAt hd s k hk.2 = x then Real.exp ((β : ℝ) * u) else 1) *
        polymerPathWeight hd β (Function.update η (kp, x) 0) s := by
  intro kp
  let j (l : ↥(Finset.Icc (1 : ℕ) N)) : ℕ+ × LatticeSite d :=
    ((⟨l.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp l.property).1⟩ : ℕ+),
      walkPositionAt hd s l.val (Finset.mem_Icc.mp l.property).2)
  let k₀ : ↥(Finset.Icc (1 : ℕ) N) := ⟨k, Finset.mem_Icc.mpr hk⟩
  let ηu : ℕ+ × LatticeSite d → ℝ := Function.update η (kp, x) u
  let η₀ : ℕ+ × LatticeSite d → ℝ := Function.update η (kp, x) 0
  have hsum : (∑ l, ηu (j l)) - ∑ l, η₀ (j l) =
      if walkPositionAt hd s k hk.2 = x then u else 0 := by
    rw [← Finset.sum_sub_distrib]
    have hsingle : (∑ l, (ηu (j l) - η₀ (j l))) = ηu (j k₀) - η₀ (j k₀) := by
      apply Finset.sum_eq_single k₀
      · intro l _ hne
        have hj : j l ≠ (kp, x) := by
          intro h
          apply hne
          apply Subtype.ext
          exact congrArg (fun p : ℕ+ × LatticeSite d => p.1.val) h
        simp only [ηu, η₀, Function.update_of_ne hj, sub_self]
      · exact fun h => False.elim (h (Finset.mem_univ k₀))
    rw [hsingle]
    by_cases hx : walkPositionAt hd s k hk.2 = x
    · have hj : j k₀ = (kp, x) := Prod.ext (Subtype.ext rfl) hx
      simp [hj, ηu, η₀, hx]
    · have hj : j k₀ ≠ (kp, x) := fun h => hx (congrArg Prod.snd h)
      simp only [ηu, η₀, Function.update_of_ne hj, sub_self, ite_eq_right hx]
  change Real.exp ((β : ℝ) * ∑ l, ηu (j l)) =
    (if walkPositionAt hd s k hk.2 = x then Real.exp ((β : ℝ) * u) else 1) *
      Real.exp ((β : ℝ) * ∑ l, η₀ (j l))
  by_cases hx : walkPositionAt hd s k hk.2 = x
  · rw [ite_eq_left hx] at hsum ⊢
    rw [← Real.exp_add]
    congr 1
    rw [sub_eq_iff_eq_add.mp hsum, mul_add]
  · rw [ite_eq_right hx] at hsum ⊢
    rw [one_mul, sub_eq_zero.mp hsum]

theorem site_tilt_denominator_pos {α Y : ℝ} (hα : 0 ≤ α ∧ α ≤ 1) (hY : 0 < Y) :
    0 < 1 - α + α * Y := by
  by_cases h : α = 0
  · simp only [h, sub_zero, zero_mul, add_zero, zero_lt_one]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hα.2)
      (mul_pos (lt_of_le_of_ne hα.1 (Ne.symm h)) hY)

theorem polymerVisitProbability_update_site {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N)
    (x : LatticeSite d) (u : ℝ) :
    let kp : ℕ+ := ⟨k, Nat.lt_of_lt_of_le Nat.zero_lt_one hk.1⟩
    let α := polymerVisitProbability hd β (Function.update η (kp, x) 0) k hk x
    polymerVisitProbability hd β (Function.update η (kp, x) u) k hk x =
      α * Real.exp ((β : ℝ) * u) / (1 - α + α * Real.exp ((β : ℝ) * u)) := by
  intro kp α
  let W (s : WalkSteps d N) := polymerPathWeight hd β (Function.update η (kp, x) 0) s
  let A := ∑ s : WalkSteps d N, if walkPositionAt hd s k hk.2 = x then W s else 0
  let Z := ∑ s : WalkSteps d N, W s
  let Y := Real.exp ((β : ℝ) * u)
  have hZ : 0 < Z := by
    let : NeZero d := ⟨hd.ne'⟩
    exact Finset.sum_pos (fun s _ => polymerPathWeight_pos hd β _ s) Finset.univ_nonempty
  have hα : α = A / Z := polymerVisitProbability_eq_weight_ratio hd β _ k hk x
  have hαZ : α * Z = A := (eq_div_iff hZ.ne').mp hα
  have hD : 0 < 1 - α + α * Y := site_tilt_denominator_pos
    ⟨polymerVisitProbability_nonneg hd β _ k hk x,
      polymerVisitProbability_le_one hd β _ k hk x⟩ (Real.exp_pos _)
  have hnum : (∑ s : WalkSteps d N, if walkPositionAt hd s k hk.2 = x
      then polymerPathWeight hd β (Function.update η (kp, x) u) s else 0) = A * Y := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [polymerPathWeight_update_site hd β η k hk x u s]
    split_ifs <;> ring
  have hden : (∑ s : WalkSteps d N, polymerPathWeight hd β (Function.update η (kp, x) u) s) =
      Z + (Y - 1) * A := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [polymerPathWeight_update_site hd β η k hk x u s]
    split_ifs <;> ring
  rw [polymerVisitProbability_eq_weight_ratio, hnum, hden]
  change A * Y / (Z + (Y - 1) * A) = α * Y / (1 - α + α * Y)
  rw [← hαZ]
  have heq : Z + (Y - 1) * (α * Z) = Z * (1 - α + α * Y) := by ring
  rw [heq]
  field_simp

end
end LeanPractice.PathOverlap.Internal
