module

public import LeanPractice.PathOverlap.Internal.RevisedModelCompatibility
import Drafts.PathOverlap.Frozen.LogPartitionFunctionIntegrability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Equality of the canonical normalized free energy and the pilot expression. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal
public section
universe u

theorem normalizedPartition_eq_scaled_partitionFunction {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    normalizedPartition hd ν β
      (fun j => η ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2)) N =
      Real.exp (-(N : ℝ) * cgf id ν β.val) *
        partitionFunction hd (⟨β.val, β.property.1.le⟩ : ℝ≥0) η N := by
  let ζ : ℕ × LatticeSite d → ℝ :=
    fun j => η ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2)
  let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  let c := Real.exp (-(N : ℝ) * cgf id ν β.val)
  have hw (s : WalkSteps d N) : pathWeight hd ν β ζ s =
      c * polymerPathWeight hd b η s :=
    pathWeight_eq_scaled_polymerPathWeight hd ν β η s
  change (∑ s, pathWeight hd ν β ζ s) / (2 * (d : ℝ)) ^ N =
    c * ((∑ s : WalkSteps d N, polymerPathWeight hd b η s) / (2 * (d : ℝ)) ^ N)
  rw [show (∑ s, pathWeight hd ν β ζ s) =
    c * ∑ s : WalkSteps d N, polymerPathWeight hd b η s from
      (Finset.sum_congr rfl (fun s _ => hw s)).trans (Finset.mul_sum ..).symm]
  exact mul_div_assoc _ _ _

theorem normalizedFiniteFreeEnergy_eq_pilot {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (N : ℕ+) (β : AdmissibleTemperature ν) :
    normalizedFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β =
      finiteFreeEnergy hd ν P
        (fun j z => ω ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2) z)
        hexp (fun _j => hLaw _) N.val β := by
  let ξ : (ℕ × LatticeSite d) → Ω → ℝ :=
    fun j z => ω ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2) z
  let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  let l := cgf id ν β.val
  have hlog : Integrable (fun z => Real.log (partitionFunction hd b (fun j => ω j z) N.val)) P :=
    LeanPractice.PathOverlap.log_partition_function_integrable ν hexp d hd Ω P ω hIndep hLaw N β
  have hp (z : Ω) : Real.log (normalizedPartition hd ν β (fun j => ξ j z) N.val) =
      Real.log (partitionFunction hd b (fun j => ω j z) N.val) - (N.val : ℝ) * l := by
    have h := normalizedPartition_eq_scaled_partitionFunction hd ν β (fun j => ω j z) N.val
    change normalizedPartition hd ν β (fun j => ξ j z) N.val =
      Real.exp (-(N.val : ℝ) * l) * partitionFunction hd b (fun j => ω j z) N.val at h
    rw [h, Real.log_mul (Real.exp_pos _).ne'
      (partitionFunction_pos hd b (fun j => ω j z) N.val).ne', Real.log_exp]
    ring
  have heq : (∫ z, Real.log (normalizedPartition hd ν β (fun j => ξ j z) N.val) ∂P) =
      (∫ z, Real.log (partitionFunction hd b (fun j => ω j z) N.val) ∂P) -
        (N.val : ℝ) * l := by
    calc
      _ = ∫ z, (Real.log (partitionFunction hd b (fun j => ω j z) N.val) -
          (N.val : ℝ) * l) ∂P := integral_congr_ae (Eventually.of_forall hp)
      _ = _ := by
        rw [integral_sub hlog (integrable_const _), integral_const, probReal_univ, one_smul]
  change (∫ z, Real.log (partitionFunction hd b (fun j => ω j z) N.val) ∂P) /
      (N.val : ℝ) - l =
    if N.val = 0 then 0 else
      (∫ z, Real.log (normalizedPartition hd ν β (fun j => ξ j z) N.val) ∂P) / (N.val : ℝ)
  split_ifs with hz
  · exact (N.property.ne' hz).elim
  · rw [heq]
    have hN : (N.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr N.property).ne'
    field_simp

end
end LeanPractice.PathOverlap.Internal
