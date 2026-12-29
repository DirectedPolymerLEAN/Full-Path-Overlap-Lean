module

public import LeanPractice.PathOverlap.Internal.PathConcatenation
public import LeanPractice.PathOverlap.Internal.IidEnvironment
import Mathlib.MeasureTheory.Integral.Prod

/-! Expected logarithms are superadditive, by independent resampling of future times. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal

public section

universe u

theorem expected_log_partition_superadditive {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (hlog : ∀ K : ℕ+, Integrable
      (fun z => Real.log (partitionFunction hd β (fun j => X j z) K.val)) P)
    (M N : ℕ+) :
    (∫ z, Real.log (partitionFunction hd β (fun j => X j z) M.val) ∂P) +
      (∫ z, Real.log (partitionFunction hd β (fun j => X j z) N.val) ∂P) ≤
      ∫ z, Real.log (partitionFunction hd β (fun j => X j z) (M + N).val) ∂P := by
  let S : Set (ℕ+ × LatticeSite d) := {j | M.val < j.1.val}
  let L (K : ℕ+) (z : Ω) := Real.log (partitionFunction hd β (fun j => X j z) K.val)
  let Q (s : WalkSteps d M.val) (z : Ω) :=
    polymerPathProbability hd β (fun j => X j z) M.val s
  let R (s : WalkSteps d M.val) (z : Ω) := Real.log
    (partitionFunction hd β (fun j => X (shiftIndex M.val
      (walkPositionAt hd s M.val le_rfl) j) z) N.val)
  have hF (K : ℕ+) : Measurable (fun η : (ℕ+ × LatticeSite d) → ℝ =>
      Real.log (partitionFunction hd β η K.val)) :=
    (measurable_partitionFunction hd β (fun j => measurable_pi_apply j) K.val).log
  have hRdist (s : WalkSteps d M.val) : IdentDistrib (R s) (L N) P P :=
    (identDistrib_reindex hm hi hLaw
      (shiftIndex_injective M.val (walkPositionAt hd s M.val le_rfl))).comp (hF N)
  have hRi (s : WalkSteps d M.val) : Integrable (R s) P :=
    (hRdist s).integrable_iff.2 (hlog N)
  have hRE (s : WalkSteps d M.val) : (∫ z, R s z ∂P) = ∫ z, L N z ∂P :=
    (hRdist s).integral_eq
  have hQi (s : WalkSteps d M.val) : Integrable (Q s) P :=
    integrable_polymerPathProbability hd β hm s
  let V (w : Ω × Ω) := L M w.1 + ∑ s : WalkSteps d M.val, Q s w.1 * R s w.2
  have hTi (s : WalkSteps d M.val) :
      Integrable (fun w : Ω × Ω => Q s w.1 * R s w.2) (P.prod P) :=
    (hQi s).mul_prod (hRi s)
  have hVi : Integrable V (P.prod P) :=
    ((hlog M).comp_fst P).add (integrable_finsetSum _ (fun s _ => hTi s))
  have hsumQ : (∑ s : WalkSteps d M.val, ∫ z, Q s z ∂P) = 1 := by
    rw [← integral_finsetSum _ (fun s _ => hQi s)]
    have hsum : (fun z => ∑ s : WalkSteps d M.val, Q s z) = fun _ : Ω => (1 : ℝ) := by
      funext z
      exact sum_polymerPathProbability hd β (fun j => X j z) M.val
    rw [hsum]
    simp only [integral_const, probReal_univ, one_smul]
  have hVE : (∫ w, V w ∂P.prod P) = (∫ z, L M z ∂P) + ∫ z, L N z ∂P := by
    calc
      _ = (∫ w : Ω × Ω, L M w.1 ∂P.prod P) +
          ∫ w : Ω × Ω, ∑ s : WalkSteps d M.val, Q s w.1 * R s w.2 ∂P.prod P :=
        integral_add ((hlog M).comp_fst P) (integrable_finsetSum _ (fun s _ => hTi s))
      _ = (∫ z, L M z ∂P) +
          ∑ s : WalkSteps d M.val, (∫ z, Q s z ∂P) * (∫ z, R s z ∂P) := by
        rw [integral_fun_fst, probReal_univ, one_smul,
          integral_finsetSum _ (fun s _ => hTi s)]
        exact congrArg (fun a : ℝ => (∫ z, L M z ∂P) + a)
          (Finset.sum_congr rfl fun s _ => integral_prod_mul (Q s) (R s))
      _ = _ := by
        simp only [hRE, ← Finset.sum_mul, hsumQ, one_mul]
  let Z (w : Ω × Ω) := Real.log
    (partitionFunction hd β (fun j => refresh S X j w) (M + N).val)
  have hZdist : IdentDistrib (L (M + N)) Z P (P.prod P) :=
    (identDistrib_refresh S hm hi).comp (hF (M + N))
  have hZi : Integrable Z (P.prod P) := hZdist.integrable_iff.1 (hlog (M + N))
  have hpoint (w : Ω × Ω) : V w ≤ Z w := by
    have hbefore (j : ℕ+ × LatticeSite d) (hj : j.1.val ≤ M.val) :
        refresh S X j w = X j w.1 := by
      have hj' : j ∉ S := Nat.not_lt_of_ge hj
      simp only [refresh, ite_eq_right hj']
    have hafter (x : LatticeSite d) :
        (fun j => refresh S X (shiftIndex M.val x j) w) =
          (fun j => X (shiftIndex M.val x j) w.2) := by
      funext j
      have hj : shiftIndex M.val x j ∈ S := Nat.lt_add_of_pos_right j.1.property
      simp only [refresh, ite_eq_left hj]
    have h := log_partitionFunction_append_ge (M := M.val) (N := N.val) hd β
      (fun j => refresh S X j w)
    have hpre := partitionFunction_congr_before hd β M.val hbefore
    have hsum : (∑ s : WalkSteps d M.val,
        polymerPathProbability hd β (fun j => refresh S X j w) M.val s *
          Real.log (partitionFunction hd β
            ((fun j => refresh S X j w) ∘ shiftIndex M.val
              (walkPositionAt hd s M.val le_rfl)) N.val)) =
        ∑ s : WalkSteps d M.val, Q s w.1 * R s w.2 := by
      apply Finset.sum_congr rfl
      intro s _
      exact congrArg₂ (· * ·) (polymerPathProbability_congr_before hd β hbefore s)
        (congrArg (fun η => Real.log (partitionFunction hd β η N.val))
          (hafter (walkPositionAt hd s M.val le_rfl)))
    change L M w.1 + (∑ s : WalkSteps d M.val, Q s w.1 * R s w.2) ≤ _
    exact (congrArg₂ (fun a b : ℝ => Real.log a + b) hpre hsum) ▸ h
  calc
    _ = ∫ w, V w ∂P.prod P := hVE.symm
    _ ≤ ∫ w, Z w ∂P.prod P := integral_mono hVi hZi hpoint
    _ = _ := hZdist.integral_eq.symm

end
end LeanPractice.PathOverlap.Internal
