module

public import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Tactic.Linarith

/-! Jensen bounds for the finite expected logarithm. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal

public section

universe u

theorem integrable_log_polymerPathWeight {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    {X : (ℕ+ × LatticeSite d) → Ω → ℝ} (hX : ∀ j, Integrable (X j) P)
    (s : WalkSteps d N) :
    Integrable (fun z => Real.log (polymerPathWeight hd β (fun j => X j z) s)) P := by
  change Integrable (fun z => Real.log (Real.exp ((β : ℝ) * ∑ k : ↥(Finset.Icc (1 : ℕ) N),
    X ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
      walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2) z))) P
  simp only [Real.log_exp]
  exact (integrable_finsetSum _ (fun k _ => hX _)).const_mul _

theorem integral_log_polymerPathWeight {Ω : Type u} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hX : ∀ j, Integrable (X j) P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (hmean : (∫ x, x ∂ν) = 0) (s : WalkSteps d N) :
    (∫ z, Real.log (polymerPathWeight hd β (fun j => X j z) s) ∂P) = 0 := by
  let j (k : ↥(Finset.Icc (1 : ℕ) N)) : ℕ+ × LatticeSite d :=
    ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
      walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)
  have hfun : (fun z => Real.log (polymerPathWeight hd β (fun j => X j z) s)) =
      (fun z => (β : ℝ) * ∑ k, X (j k) z) := by
    funext z
    exact Real.log_exp _
  rw [hfun, integral_const_mul, integral_finsetSum _ (fun k _ => hX (j k))]
  have he (k : ↥(Finset.Icc (1 : ℕ) N)) : (∫ z, X (j k) z ∂P) = 0 :=
    (hLaw (j k)).integral_eq.trans hmean
  simp only [he, Finset.sum_const_zero, mul_zero]

theorem expected_log_partition_nonneg {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (hLaw : ∀ j, IdentDistrib (X j) id P ν) (hmean : (∫ x, x ∂ν) = 0)
    (N : ℕ) (hlog : Integrable (fun z => Real.log (partitionFunction hd β (fun j => X j z) N)) P) :
    0 ≤ ∫ z, Real.log (partitionFunction hd β (fun j => X j z) N) ∂P := by
  let : NeZero d := ⟨hd.ne'⟩
  have hX (j : ℕ+ × LatticeSite d) : Integrable (X j) P :=
    (hLaw j).integrable_iff.2 (integrable_disorder_id hexp)
  let A (z : Ω) := (∑ s : WalkSteps d N,
    Real.log (polymerPathWeight hd β (fun j => X j z) s)) / (Fintype.card (WalkSteps d N) : ℝ)
  have hAi : Integrable A P :=
    (integrable_finsetSum _ (fun s _ => integrable_log_polymerPathWeight hd β hX s)).div_const _
  have hA : (∫ z, A z ∂P) = 0 := by
    rw [show A = _ from rfl, integral_div,
      integral_finsetSum _ (fun s _ => integrable_log_polymerPathWeight hd β hX s)]
    have he (s : WalkSteps d N) :
        (∫ z, Real.log (polymerPathWeight hd β (fun j => X j z) s) ∂P) = 0 :=
      integral_log_polymerPathWeight hd β ν P X hX hLaw hmean s
    simp only [he, Finset.sum_const_zero, zero_div]
  calc
    0 = ∫ z, A z ∂P := hA.symm
    _ ≤ _ := integral_mono hAi hlog (fun z => by
      have h := mean_log_le_log_mean (fun s : WalkSteps d N =>
        polymerPathWeight_pos hd β (fun j => X j z) s)
      simpa only [A, partitionFunction, card_walkSteps] using h)

theorem expected_log_partition_le {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (hβ : β.val ∈ integrableExpSet id ν) (N : ℕ)
    (hlog : Integrable (fun z => Real.log (partitionFunction hd β (fun j => X j z) N)) P) :
    (∫ z, Real.log (partitionFunction hd β (fun j => X j z) N) ∂P) ≤
      (N : ℝ) * cgf id ν β.val := by
  let Z (z : Ω) := partitionFunction hd β (fun j => X j z) N
  let m : ℝ := mgf id ν β.val ^ N
  have hm : 0 < m := pow_pos (mgf_pos hβ) N
  have hZi : Integrable Z P := integrable_partitionFunction hd ν P X hi hLaw N β hβ
  have hEZ : (∫ z, Z z ∂P) = m := integral_partitionFunction hd ν P X hi hLaw N β hβ
  have hG : Integrable (fun z => Real.log m + (Z z / m - 1)) P :=
    (integrable_const _).add ((hZi.div_const _).sub (integrable_const _))
  have hR : Integrable (fun z => Z z / m - 1) P :=
    (hZi.div_const m).sub (integrable_const (1 : ℝ))
  have hGmean : (∫ z, Real.log m + (Z z / m - 1) ∂P) = Real.log m := by
    calc
      _ = (∫ _ : Ω, Real.log m ∂P) + (∫ z, Z z / m - 1 ∂P) :=
        integral_add (integrable_const (Real.log m)) hR
      _ = Real.log m + ((∫ z, Z z / m ∂P) - (∫ _ : Ω, (1 : ℝ) ∂P)) := by
        rw [integral_const, probReal_univ, one_smul]
        congr 1
        exact integral_sub (hZi.div_const m) (integrable_const (1 : ℝ))
      _ = Real.log m := by
        rw [integral_div, hEZ]
        simp only [integral_const, probReal_univ, one_smul,
          div_self hm.ne', sub_self, add_zero]
  have hle : (∫ z, Real.log (Z z) ∂P) ≤ Real.log m := by
    rw [← hGmean]
    apply integral_mono hlog hG
    intro z
    have hz : 0 < Z z := partitionFunction_pos hd β (fun j => X j z) N
    have h := Real.log_le_sub_one_of_pos (div_pos hz hm)
    rw [Real.log_div hz.ne' hm.ne'] at h
    linarith only [h]
  simpa only [m, cgf, Real.log_pow] using hle

end
end LeanPractice.PathOverlap.Internal
