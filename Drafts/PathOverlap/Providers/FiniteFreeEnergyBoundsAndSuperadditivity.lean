module

public import LeanPractice.PathOverlap.FreeEnergies
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Drafts.PathOverlap.Frozen.LogPartitionFunctionIntegrability
import LeanPractice.PathOverlap.Internal.FiniteFreeEnergyBounds
import LeanPractice.PathOverlap.Internal.FreeEnergySuperadditivity

/-! Jensen bounds and concatenation for the original finite free energy. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap.Internal
public section

public theorem original_finite_free_energy_bounds_and_superadditivity : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (β : AdmissibleTemperature ν),
  let fN : ℕ+ → ℝ :=
    fun N => originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β
  (∀ N : ℕ+, 0 ≤ fN N ∧ fN N ≤ cgf id ν β.val) ∧
  (∀ M N : ℕ+,
    (M.val : ℝ) * fN M + (N.val : ℝ) * fN N ≤
      ((M + N).val : ℝ) * fN (M + N))
) :=
by
  intro ν _ hmean hsecond hexp d hd Ω _ P _ ω hIndep hLaw β
  let b : ℝ≥0 := ⟨β.val, le_of_lt β.property.1⟩
  let X (j : ℕ+ × LatticeSite d) := (hLaw j).aemeasurable_fst.mk (ω j)
  have hm (j : ℕ+ × LatticeSite d) : Measurable (X j) :=
    (hLaw j).aemeasurable_fst.measurable_mk
  have hae (j : ℕ+ × LatticeSite d) : ω j =ᵐ[P] X j :=
    (hLaw j).aemeasurable_fst.ae_eq_mk
  have hX : ∀ᵐ z ∂P, (fun j => ω j z) = (fun j => X j z) :=
    (ae_all_iff.2 hae).mono fun _ hz => funext hz
  have hXi : iIndepFun X P := iIndepFun.congr hae hIndep
  have hXL (j : ℕ+ × LatticeSite d) : IdentDistrib (X j) id P ν :=
    (IdentDistrib.of_ae_eq (hLaw j).aemeasurable_fst (hae j)).symm.trans (hLaw j)
  let L (N : ℕ+) := ∫ z, Real.log (partitionFunction hd b (fun j => X j z) N.val) ∂P
  have hlog (N : ℕ+) :
      Integrable (fun z => Real.log (partitionFunction hd b (fun j => X j z) N.val)) P :=
    LeanPractice.PathOverlap.log_partition_function_integrable
      ν hexp d hd Ω P X hXi hXL N β
  have hEq (N : ℕ+) : originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β =
      L N / (N.val : ℝ) := by
    change (∫ z, Real.log (partitionFunction hd b (fun j => ω j z) N.val) ∂P) /
      (N.val : ℝ) = _
    exact congrArg (fun a : ℝ => a / (N.val : ℝ))
      (integral_congr_ae (hX.mono fun z hz =>
        congrArg (fun η => Real.log (partitionFunction hd b η N.val)) hz))
  change (∀ N : ℕ+, 0 ≤ originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β ∧
    originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β ≤ cgf id ν β.val) ∧ _
  constructor
  · intro N
    rw [hEq]
    have hN : (0 : ℝ) < N.val := Nat.cast_pos.mpr N.property
    constructor
    · exact div_nonneg
        (expected_log_partition_nonneg hd b ν P X hexp hXL hmean N.val (hlog N)) hN.le
    · apply (div_le_iff₀ hN).2
      simpa only [mul_comm] using
        expected_log_partition_le hd b ν P X hXi hXL β.property.2 N.val (hlog N)
  · intro M N
    change (M.val : ℝ) * originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw M β +
      (N.val : ℝ) * originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β ≤
        ((M + N).val : ℝ) * originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw (M + N) β
    rw [hEq M, hEq N, hEq (M + N)]
    have hM : (M.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr M.property).ne'
    have hN : (N.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr N.property).ne'
    have hMN : ((M + N).val : ℝ) ≠ 0 := (Nat.cast_pos.mpr (M + N).property).ne'
    rw [mul_div_cancel₀ _ hM, mul_div_cancel₀ _ hN, mul_div_cancel₀ _ hMN]
    exact expected_log_partition_superadditive hd b ν P X hm hXi hXL hlog M N

end
end LeanPractice.PathOverlap.Internal
