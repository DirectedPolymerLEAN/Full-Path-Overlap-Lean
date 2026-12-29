module

public import LeanPractice.PathOverlap.Internal.RevisedModelCompatibility
public import LeanPractice.PathOverlap.Internal.FiniteExponentialConvexity
import all LeanPractice.PathOverlap.Internal.FreeEnergyDerivative
import Mathlib.Analysis.Convex.Deriv

/-! Convexity of the finite exponential-sum coordinate already used in the pilot.
Only its restriction to positive admissible temperatures is identified with
the manuscript's finite free energy. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology

namespace LeanPractice.PathOverlap.Internal
public section
universe u

theorem convexOn_finiteFreeEnergyCoordinate {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ × LatticeSite d) → Ω → ℝ)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (hLaw : ∀ j, IdentDistrib (X j) id P ν) (hm : ∀ j, Measurable (X j))
    (N : ℕ) (hN : 0 < N) :
    ConvexOn ℝ univ (rawFiniteFreeEnergy hd ν P X hexp hLaw N hN) := by
  let : NeZero d := ⟨hd.ne'⟩
  have hc : 0 < (2 * (d : ℝ)) ^ N :=
    pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hd)) N
  have hp (z : Ω) : ConvexOn ℝ univ (rawLog (fun j => X j z) N) := by
    convert (convexOn_log_sum_exp (pathEnergy (N := N) (fun j => X j z))).add_const
      (-Real.log ((2 * (d : ℝ)) ^ N)) using 1
    funext t
    change Real.log ((∑ s : WalkSteps d N, Real.exp (t * pathEnergy (fun j => X j z) s)) /
      (2 * (d : ℝ)) ^ N) = _
    simp only [Pi.add_apply, Real.log_div (sum_exp_path_pos hd _ t).ne' hc.ne', sub_eq_add_neg]
  have hX (j : (ℕ × LatticeSite d)) : Integrable (X j) P :=
    (hLaw j).integrable_iff.2 (integrable_disorder_id hexp)
  have hInt (t : ℝ) : Integrable (fun z => rawLog (fun j => X j z) N t) P := by
    have h := integrable_log_mean_exp
      (fun s : WalkSteps d N => (integrable_finsetSum Finset.univ (fun (k : Fin N) _ => hX
        (k.val, walkPosition s k))).const_mul t)
      (fun s : WalkSteps d N => (Finset.measurable_sum Finset.univ (fun (k : Fin N) _ => hm
        (k.val, walkPosition s k))).const_mul t)
    simpa only [rawLog, pathEnergy, card_walkSteps] using h
  have hg := integral_convexOn_of_integrand_ae convex_univ
    (Eventually.of_forall hp) (fun t _ => hInt t)
  change ConvexOn ℝ univ (fun t => (∫ z, rawLog (fun j => X j z) N t ∂P) / (N : ℝ))
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy p q hp hq hpq
  simp only [smul_eq_mul]
  have h := hg.2 hx hy hp hq hpq
  simp only [smul_eq_mul] at h
  calc
    _ ≤ (p * (∫ z, rawLog (fun j => X j z) N x ∂P) +
      q * (∫ z, rawLog (fun j => X j z) N y ∂P)) / (N : ℝ) :=
        div_le_div_of_nonneg_right h (Nat.cast_nonneg N)
    _ = _ := by ring

theorem differentiable_finiteFreeEnergyCoordinate {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ × LatticeSite d) → Ω → ℝ)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (hLaw : ∀ j, IdentDistrib (X j) id P ν) (hm : ∀ j, Measurable (X j))
    (N : ℕ) (hN : 0 < N) :
    Differentiable ℝ (rawFiniteFreeEnergy hd ν P X hexp hLaw N hN) := by
  intro t
  exact ((hasDerivAt_expectedRawLog hd hm
    (fun j => (hLaw j).integrable_iff.2 (integrable_disorder_id hexp)) N t).div_const
      (N : ℝ)).differentiableAt

end
end LeanPractice.PathOverlap.Internal
