module

public import LeanPractice.PathOverlap.Internal.PathConcatenation
public import LeanPractice.PathOverlap.Frozen.RawFiniteFreeEnergy
public import LeanPractice.PathOverlap.FreeEnergies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact correspondence of the physical-time definitions with the checked pilot model. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal

public section

universe u

theorem walkPositionAt_succ {d N : ℕ} (hd : 0 < d) (s : WalkSteps d N) (k : Fin N) :
    walkPositionAt hd s (k.val + 1) (by omega) = walkPosition s k := by
  funext i
  unfold walkPositionAt walkPosition
  apply Finset.sum_congr rfl
  intro j _
  have h : j.val < k.val + 1 ↔ j ≤ k := by
    change j.val < k.val + 1 ↔ j.val ≤ k.val
    omega
  simp only [h]

theorem polymerPathWeight_eq_shifted {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) :
    polymerPathWeight hd β η s =
      Real.exp ((β : ℝ) * ∑ k : Fin N,
        η ((⟨k.val + 1, Nat.succ_pos _⟩ : ℕ+), walkPosition s k)) := by
  rw [polymerPathWeight_eq_fin]
  simp only [walkPositionAt_succ]

theorem originalFiniteFreeEnergy_eq_pilot {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (N : ℕ+) (β : AdmissibleTemperature ν) :
    originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β =
      rawFiniteFreeEnergy hd ν P
        (fun j z => ω ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2) z)
        hexp (fun _j => hLaw _) N.val N.property β.val := by
  change (∫ z, Real.log ((∑ s : WalkSteps d N.val,
    polymerPathWeight hd (⟨β.val, β.property.1.le⟩ : ℝ≥0) (fun j => ω j z) s) /
      (2 * (d : ℝ)) ^ N.val) ∂P) / (N.val : ℝ) = _
  apply congrArg (fun f : Ω → ℝ => (∫ z, f z ∂P) / (N.val : ℝ))
  funext z
  apply congrArg (fun a : ℝ => Real.log (a / (2 * (d : ℝ)) ^ N.val))
  apply Finset.sum_congr rfl
  intro s _
  exact polymerPathWeight_eq_shifted hd (⟨β.val, β.property.1.le⟩ : ℝ≥0)
    (fun j => ω j z) s

theorem pathWeight_eq_scaled_polymerPathWeight {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) :
    pathWeight hd ν β
      (fun j => η ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2)) s =
      Real.exp (-(N : ℝ) * cgf id ν β.val) *
        polymerPathWeight hd (⟨β.val, β.property.1.le⟩ : ℝ≥0) η s := by
  let ζ : ℕ × LatticeSite d → ℝ :=
    fun j => η ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2)
  let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  have hw : polymerPathWeight hd b η s =
      Real.exp (β.val * ∑ k : Fin N, ζ (k.val, walkPosition s k)) :=
    polymerPathWeight_eq_shifted hd b η s
  have hs : (∑ k : Fin N, (β.val * ζ (k.val, walkPosition s k) - cgf id ν β.val)) =
      -(N : ℝ) * cgf id ν β.val + β.val * ∑ k : Fin N, ζ (k.val, walkPosition s k) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  calc
    pathWeight hd ν β ζ s =
        Real.exp (∑ k : Fin N, (β.val * ζ (k.val, walkPosition s k) - cgf id ν β.val)) := by
      rw [pathWeight, Real.exp_sum]
    _ = Real.exp (-(N : ℝ) * cgf id ν β.val +
        β.val * ∑ k : Fin N, ζ (k.val, walkPosition s k)) := congrArg Real.exp hs
    _ = Real.exp (-(N : ℝ) * cgf id ν β.val) * polymerPathWeight hd b η s := by
      rw [Real.exp_add, hw]

theorem polymerMarginal_eq_visitProbability {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : ℕ+ × LatticeSite d → ℝ) (k : Fin N) (x : LatticeSite d) :
    polymerMarginal hd ν β
      (fun j => η ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2)) k x =
      polymerVisitProbability hd (⟨β.val, β.property.1.le⟩ : ℝ≥0) η (k.val + 1)
        ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt k.isLt⟩ x := by
  unfold polymerMarginal polymerVisitProbability polymerPathProbability
  simp only [walkPositionAt_succ, pathWeight_eq_scaled_polymerPathWeight]
  have hfactor := (Real.exp_pos (-(N : ℝ) * cgf id ν β.val)).ne'
  have hn : (∑ s : WalkSteps d N,
      if walkPosition s k = x then
        Real.exp (-(N : ℝ) * cgf id ν β.val) *
          polymerPathWeight hd (⟨β.val, β.property.1.le⟩ : ℝ≥0) η s else 0) =
      Real.exp (-(N : ℝ) * cgf id ν β.val) *
        ∑ s : WalkSteps d N,
          if walkPosition s k = x then
            polymerPathWeight hd (⟨β.val, β.property.1.le⟩ : ℝ≥0) η s else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp only [mul_zero]
  rw [hn, ← Finset.mul_sum, mul_div_mul_left _ _ hfactor]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp only [zero_div]

theorem expected_full_overlap_eq_pilot {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) :
    expectedIntervalOverlap (N := N.val) hd (⟨β.val, β.property.1.le⟩ : ℝ≥0) η
      1 N.val le_rfl (Nat.succ_le_of_lt N.property) le_rfl =
      fullPathOverlap hd ν β
        (fun j => η ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2)) N.val N.property := by
  unfold expectedIntervalOverlap fullPathOverlap
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  congr 1
  rw [← (timeIndexEquiv N.val).sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  simp only [timeIndexEquiv, Equiv.coe_fn_mk, walkPositionAt_succ,
    polymerMarginal_eq_visitProbability]

end
end LeanPractice.PathOverlap.Internal
