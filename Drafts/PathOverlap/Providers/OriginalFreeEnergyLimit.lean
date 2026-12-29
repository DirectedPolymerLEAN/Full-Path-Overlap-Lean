module

public import LeanPractice.PathOverlap.FreeEnergies
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Drafts.PathOverlap.Frozen.FiniteFreeEnergyBoundsAndSuperadditivity
import LeanPractice.PathOverlap.Internal.PositiveSuperadditiveLimit
import LeanPractice.PathOverlap.Internal.OriginalLogConvergence
import Drafts.PathOverlap.Frozen.LogPartitionFunctionIntegrability

/-! The original free-energy limit from deterministic superadditivity and disorder concentration. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology NNReal
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap.Internal
public section

private theorem deterministic_original_free_energy_limit
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (d : ℕ) (hd : 0 < d) (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (β : AdmissibleTemperature ν) :
    ∃ f : ℝ,
      Tendsto (fun N : ℕ+ => originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β)
        atTop (𝓝 f) ∧
      (∀ N : ℕ+, originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β ≤ f) ∧
      0 ≤ f ∧ f ≤ cgf id ν β.val := by
  have h := LeanPractice.PathOverlap.original_finite_free_energy_bounds_and_superadditivity
    ν hmean hsecond hexp d hd Ω P ω hIndep hLaw β
  exact exists_limit_of_superadditive_pnat
    (fun N => originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β) (cgf id ν β.val)
    (fun N => (h.1 N).1) (fun N => (h.1 N).2) h.2


public theorem exists_unique_original_free_energy_limit : (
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
  let H : ℕ+ → Ω → ℝ := fun N z =>
    Real.log (partitionFunction hd
      (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0)
      (fun j => ω j z) N.val) / (N.val : ℝ)
  ∃! f : ℝ,
    Tendsto
      (fun N : ℕ+ => originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β)
      atTop (𝓝 f) ∧
    (∀ᵐ z ∂P, Tendsto (fun N : ℕ+ => H N z) atTop (𝓝 f)) ∧
    (∀ N : ℕ+, Integrable (fun z => |H N z - f|) P) ∧
    Tendsto (fun N : ℕ+ => ∫ z, |H N z - f| ∂P) atTop (𝓝 (0 : ℝ)) ∧
    (∀ N : ℕ+, originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β ≤ f) ∧
    0 ≤ f ∧ f ≤ cgf id ν β.val
) :=
by
  intro ν _ hmean hsecond hexp d hd Ω _ P _ ω hIndep hLaw β
  let b : ℝ≥0 := ⟨β.val, le_of_lt β.property.1⟩
  let H (N : ℕ+) (z : Ω) :=
    Real.log (partitionFunction hd b (fun j => ω j z) N.val) / (N.val : ℝ)
  let X (j : ℕ+ × LatticeSite d) := (hLaw j).aemeasurable_fst.mk (ω j)
  have hm (j : ℕ+ × LatticeSite d) : Measurable (X j) :=
    (hLaw j).aemeasurable_fst.measurable_mk
  have hae (j : ℕ+ × LatticeSite d) : ω j =ᵐ[P] X j :=
    (hLaw j).aemeasurable_fst.ae_eq_mk
  have hField : ∀ᵐ z ∂P, (fun j => ω j z) = (fun j => X j z) :=
    (ae_all_iff.2 hae).mono fun _ hz => funext hz
  have hXi : iIndepFun X P := iIndepFun.congr hae hIndep
  have hXL (j : ℕ+ × LatticeSite d) : IdentDistrib (X j) id P ν :=
    (IdentDistrib.of_ae_eq (hLaw j).aemeasurable_fst (hae j)).symm.trans (hLaw j)
  let HX (n : ℕ) (z : Ω) :=
    Real.log (partitionFunction hd b (fun j => X j z) n) / (n : ℝ)
  have hLogX (n : ℕ) (hn : 0 < n) :
      Integrable (fun z => Real.log (partitionFunction hd b (fun j => X j z) n)) P :=
    LeanPractice.PathOverlap.log_partition_function_integrable
      ν hexp d hd Ω P X hXi hXL ⟨n, hn⟩ β
  have hHX (N : ℕ+) : Integrable (HX N.val) P := (hLogX N.val N.property).div_const N.val
  have hPathEq (N : ℕ+) : H N =ᵐ[P] HX N.val :=
    hField.mono fun z hz => congrArg
      (fun η => Real.log (partitionFunction hd b η N.val) / (N.val : ℝ)) hz
  have hEX (N : ℕ+) : (∫ z, HX N.val z ∂P) =
      originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β := by
    calc
      _ = ∫ z, H N z ∂P := integral_congr_ae (hPathEq N).symm
      _ = _ := integral_div _ _
  obtain ⟨f, hdet, hbound, hlo, hhi⟩ :=
    deterministic_original_free_energy_limit ν hmean hsecond hexp d hd Ω P ω hIndep hLaw β
  have hMean : Tendsto (fun N : ℕ+ => ∫ z, HX N.val z ∂P) atTop (𝓝 f) :=
    hdet.congr' (Eventually.of_forall fun N => (hEX N).symm)
  obtain ⟨a, ha, he⟩ := hexp
  have hC := centered_log_partition_average_converges hd b β.property.1 ν a ha he P X hm hXi hXL hLogX
  have hCa : ∀ᵐ z ∂P, Tendsto (fun N : ℕ+ => HX N.val z - ∫ w, HX N.val w ∂P)
      atTop (𝓝 (0 : ℝ)) := hC.1.mono fun z hz => hz.comp tendsto_PNat_val_atTop_atTop
  have hCm : Tendsto (fun N : ℕ+ => ∫ z, |HX N.val z - ∫ w, HX N.val w ∂P| ∂P)
      atTop (𝓝 (0 : ℝ)) := hC.2.comp tendsto_PNat_val_atTop_atTop
  have hJoint := convergence_of_centered_convergence P (fun N : ℕ+ => HX N.val) atTop hHX f hMean hCa hCm
  have hAe : ∀ᵐ z ∂P, Tendsto (fun N : ℕ+ => H N z) atTop (𝓝 f) := by
    filter_upwards [hField, hJoint.1] with z hz ht
    apply ht.congr'
    exact Eventually.of_forall fun N => (congrArg
      (fun η => Real.log (partitionFunction hd b η N.val) / (N.val : ℝ)) hz).symm
  have hInt (N : ℕ+) : Integrable (fun z => |H N z - f|) P := by
    have hLog := LeanPractice.PathOverlap.log_partition_function_integrable
      ν ⟨a, ha, he⟩ d hd Ω P ω hIndep hLaw N β
    exact ((hLog.div_const N.val).sub (integrable_const f)).abs
  have hL1 : Tendsto (fun N : ℕ+ => ∫ z, |H N z - f| ∂P) atTop (𝓝 (0 : ℝ)) := by
    apply hJoint.2.2.congr'
    apply Eventually.of_forall
    intro N
    apply integral_congr_ae
    exact (hPathEq N).mono fun z hz => congrArg (fun r : ℝ => |r - f|) hz.symm
  refine ⟨f, ⟨hdet, hAe, hInt, hL1, hbound, hlo, hhi⟩, ?_⟩
  intro g hg
  exact tendsto_nhds_unique hg.1 hdet

end
end LeanPractice.PathOverlap.Internal
