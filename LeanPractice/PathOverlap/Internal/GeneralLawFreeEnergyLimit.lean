module

public import LeanPractice.PathOverlap.FreeEnergies
public import LeanPractice.PathOverlap.Internal.GeneralLawFreeEnergyBounds
import LeanPractice.PathOverlap.Internal.FreeEnergySuperadditivity
import LeanPractice.PathOverlap.Internal.OriginalLogConvergence
import Drafts.PathOverlap.Frozen.LogPartitionFunctionIntegrability

/-! Scalar quenched limits without centering, variance normalization or nondegeneracy. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem exists_deterministic_free_energy_limit_general
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hl : ∀ j, IdentDistrib (X j) id P ν) (β : AdmissibleTemperature ν)
    (hlog : ∀ N : ℕ+, Integrable (fun z => Real.log (partitionFunction hd
      (⟨β.val, β.property.1.le⟩ : ℝ≥0) (fun j => X j z) N.val)) P) :
    ∃ f : ℝ,
      Tendsto (fun N : ℕ+ => originalFiniteFreeEnergy hd ν P X hexp hi hl N β)
        atTop (𝓝 f) ∧
      (∀ N : ℕ+, originalFiniteFreeEnergy hd ν P X hexp hi hl N β ≤ f) ∧
      β.val * (∫ x, x ∂ν) ≤ f ∧ f ≤ cgf id ν β.val := by
  let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  have hX (j : ℕ+ × LatticeSite d) : Integrable (X j) P :=
    (hl j).integrable_iff.2 (integrable_disorder_id hexp)
  apply exists_limit_of_superadditive_pnat_lower_bound
    (fun N => originalFiniteFreeEnergy hd ν P X hexp hi hl N β)
    (β.val * (∫ x, x ∂ν)) (cgf id ν β.val)
  · intro N
    have hN : (0 : ℝ) < N.val := Nat.cast_pos.mpr N.property
    change β.val * (∫ x, x ∂ν) ≤
      (∫ z, Real.log (partitionFunction hd b (fun j => X j z) N.val) ∂P) / (N.val : ℝ)
    apply (le_div_iff₀ hN).2
    calc
      _ = (N.val : ℝ) * (b : ℝ) * (∫ x, x ∂ν) := by
        change (β.val * (∫ x, x ∂ν)) * (N.val : ℝ) =
          (N.val : ℝ) * β.val * (∫ x, x ∂ν)
        ring
      _ ≤ _ := expected_log_partition_ge_mean hd b ν P X hX hl N.val (hlog N)
  · intro N
    have hN : (0 : ℝ) < N.val := Nat.cast_pos.mpr N.property
    change (∫ z, Real.log (partitionFunction hd b (fun j => X j z) N.val) ∂P) /
      (N.val : ℝ) ≤ cgf id ν β.val
    apply (div_le_iff₀ hN).2
    simpa only [mul_comm] using
      expected_log_partition_le hd b ν P X hi hl β.property.2 N.val (hlog N)
  · intro M N
    change (M.val : ℝ) * ((∫ z, Real.log
      (partitionFunction hd b (fun j => X j z) M.val) ∂P) / (M.val : ℝ)) +
      (N.val : ℝ) * ((∫ z, Real.log
      (partitionFunction hd b (fun j => X j z) N.val) ∂P) / (N.val : ℝ)) ≤
      ((M + N).val : ℝ) * ((∫ z, Real.log
      (partitionFunction hd b (fun j => X j z) (M + N).val) ∂P) / ((M + N).val : ℝ))
    have hM : (M.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr M.property).ne'
    have hN : (N.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr N.property).ne'
    have hMN : ((M + N).val : ℝ) ≠ 0 := (Nat.cast_pos.mpr (M + N).property).ne'
    rw [mul_div_cancel₀ _ hM, mul_div_cancel₀ _ hN, mul_div_cancel₀ _ hMN]
    exact expected_log_partition_superadditive hd b ν P X hm hi hl hlog M N

theorem exists_unique_free_energy_limit_general
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (β : AdmissibleTemperature ν) :
    let H (N : ℕ+) (z : Ω) := Real.log (partitionFunction hd
      (⟨β.val, β.property.1.le⟩ : ℝ≥0) (fun j => ω j z) N.val) / (N.val : ℝ)
    ∃! f : ℝ,
      Tendsto (fun N : ℕ+ => originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β)
        atTop (𝓝 f) ∧
      (∀ᵐ z ∂P, Tendsto (fun N : ℕ+ => H N z) atTop (𝓝 f)) ∧
      (∀ N : ℕ+, Integrable (fun z => |H N z - f|) P) ∧
      Tendsto (fun N : ℕ+ => ∫ z, |H N z - f| ∂P) atTop (𝓝 (0 : ℝ)) ∧
      (∀ N : ℕ+, originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β ≤ f) ∧
      β.val * (∫ x, x ∂ν) ≤ f ∧ f ≤ cgf id ν β.val := by
  intro H
  let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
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
  let HX (n : ℕ) (z : Ω) := Real.log (partitionFunction hd b (fun j => X j z) n) / (n : ℝ)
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
  have hEq (N : ℕ+) : originalFiniteFreeEnergy hd ν P X hexp hXi hXL N β =
      originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β := by
    calc
      _ = ∫ z, HX N.val z ∂P := (integral_div _ _).symm
      _ = _ := hEX N
  obtain ⟨f, hdetX, hboundX, hlo, hhi⟩ :=
    exists_deterministic_free_energy_limit_general hd ν hexp Ω P X hm hXi hXL β
      (fun N => hLogX N.val N.property)
  have hdet : Tendsto (fun N : ℕ+ =>
      originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β) atTop (𝓝 f) :=
    hdetX.congr' (Eventually.of_forall hEq)
  have hbound (N : ℕ+) : originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β ≤ f := by
    rw [← hEq N]
    exact hboundX N
  have hMean : Tendsto (fun N : ℕ+ => ∫ z, HX N.val z ∂P) atTop (𝓝 f) :=
    hdet.congr' (Eventually.of_forall fun N => (hEX N).symm)
  obtain ⟨a, ha, he⟩ := hexp
  have hC := centered_log_partition_average_converges hd b β.property.1 ν a ha he
    P X hm hXi hXL hLogX
  have hCa : ∀ᵐ z ∂P, Tendsto (fun N : ℕ+ => HX N.val z - ∫ w, HX N.val w ∂P)
      atTop (𝓝 (0 : ℝ)) :=
    hC.1.mono fun z hz => hz.comp tendsto_PNat_val_atTop_atTop
  have hCm : Tendsto (fun N : ℕ+ => ∫ z, |HX N.val z - ∫ w, HX N.val w ∂P| ∂P)
      atTop (𝓝 (0 : ℝ)) := hC.2.comp tendsto_PNat_val_atTop_atTop
  have hJoint := convergence_of_centered_convergence P (fun N : ℕ+ => HX N.val)
    atTop hHX f hMean hCa hCm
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
