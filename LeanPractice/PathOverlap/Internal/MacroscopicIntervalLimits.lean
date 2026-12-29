module

public import LeanPractice.PathOverlap.Internal.UniformShiftedPartitionConcentration
public import LeanPractice.PathOverlap.Internal.IntervalPartitionBounds
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Uniform passage from segment means to infinite-volume free energies, with
the supremum outside the disorder expectation as in the manuscript. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem eventually_abs_le_of_macroscopic_index (u : ℕ+ → ℝ) (f : ℝ)
    (hu : Tendsto u atTop (𝓝 f)) (η : ℝ) (hη : 0 < η) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ+ in atTop, ∀ m : ℕ+, η * (N.val : ℝ) ≤ (m.val : ℝ) → |u m - f| ≤ ε := by
  have he : ∀ᶠ m : ℕ+ in atTop, |u m - f| < ε := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 hu ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.1 he
  have hcast : Tendsto (fun N : ℕ+ => (N.val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have htop := Filter.Tendsto.const_mul_atTop hη hcast
  filter_upwards [htop.eventually (eventually_ge_atTop (M.val : ℝ))] with N hN
  intro m hm
  have hmM : M ≤ m := by
    change M.val ≤ m.val
    exact_mod_cast hN.trans hm
  exact (hM m hmM).le

theorem integral_interval_log_ratio_error_le {Ω : Type*} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0 < d) (β γ : ℝ≥0) (t : ℝ) (hγ : (γ : ℝ) = (β : ℝ) + t)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hX : ∀ j, Integrable (X j) P)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (μb μg : ℕ → ℝ) (Eb Eg : Ω → ℝ) (hEbi : Integrable Eb P) (hEgi : Integrable Eg P)
    (hbb : ∀ v n : ℕ, v ≤ N → n ≤ N → ∀ x ∈ latticeBox d N, ∀ z : Ω,
      |Real.log (partitionFunction hd β (fun j => X (shiftIndex v x j) z) n) - μb n| ≤ Eb z)
    (hbg : ∀ v n : ℕ, v ≤ N → n ≤ N → ∀ x ∈ latticeBox d N, ∀ z : Ω,
      |Real.log (partitionFunction hd γ (fun j => X (shiftIndex v x j) z) n) - μg n| ≤ Eg z)
    (c : ℝ) :
    (∫ z, |Real.log (intervalPerturbedPartitionFunction hd β (fun j => X j z) a b ha hab hb t /
      partitionFunction hd β (fun j => X j z) N) / ((Finset.Icc a b).card : ℝ) - c| ∂P) ≤
      ((∫ z, Eg z ∂P) + 3 * ∫ z, Eb z ∂P) / ((Finset.Icc a b).card : ℝ) +
        |(μg (Finset.Icc a b).card - μb (Finset.Icc a b).card) / ((Finset.Icc a b).card : ℝ) - c| := by
  let m : ℝ := (Finset.Icc a b).card
  let v : ℝ := μg (Finset.Icc a b).card - μb (Finset.Icc a b).card
  let R (z : Ω) := Real.log (intervalPerturbedPartitionFunction hd β (fun j => X j z) a b ha hab hb t /
    partitionFunction hd β (fun j => X j z) N)
  have hm : 0 < m := interval_card_pos ha hab hb
  have hRi : Integrable (fun z => |R z / m - c|) P :=
    integrable_interval_log_ratio_error hd P X hX β a b ha hab hb t c
  have hE : Integrable (fun z => Eg z + 3 * Eb z) P := hEgi.add (hEbi.const_mul 3)
  have hBi : Integrable (fun z => (Eg z + 3 * Eb z) / m + |v / m - c|) P :=
    (hE.div_const m).add (integrable_const _)
  have hpoint (z : Ω) : |R z / m - c| ≤ (Eg z + 3 * Eb z) / m + |v / m - c| := by
    calc
      _ = |(R z - v) / m + (v / m - c)| := by congr 1; ring
      _ ≤ |(R z - v) / m| + |v / m - c| := abs_add_le _ _
      _ = |R z - v| / m + |v / m - c| := by rw [abs_div, abs_of_pos hm]
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right
        (abs_interval_log_ratio_sub_means_le hd β γ t hγ (fun j => X j z) a b ha hab hb
          μb μg (Eb z) (Eg z) (fun v n hv hn x hx => hbb v n hv hn x hx z)
          (fun v n hv hn x hx => hbg v n hv hn x hx z)) hm.le) le_rfl
  calc
    _ ≤ ∫ z, (Eg z + 3 * Eb z) / m + |v / m - c| ∂P := integral_mono hRi hBi hpoint
    _ = _ := by
      rw [integral_add (hE.div_const m) (integrable_const _), integral_div,
        integral_add hEgi (hEbi.const_mul 3), integral_const_mul,
        integral_const, probReal_univ, one_smul]

theorem interval_log_ratio_limit_of_measurable_iid {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P) (hl : ∀ j, IdentDistrib (X j) id P ν)
    (β γ : AdmissibleTemperature ν) (t : ℝ) (hγ : γ.val = β.val + t)
    (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1) :
    let f : AdmissibleTemperature ν → ℝ := originalFreeEnergy hd ν hmean hsecond hexp
    Tendsto (fun N : ℕ+ => sSup {q : ℝ |
      ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
        η * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧
        q = ∫ z, |Real.log (intervalPerturbedPartitionFunction hd
          (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) (fun j => X j z) a b ha hab hb t /
          partitionFunction hd (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) (fun j => X j z) N.val) /
          ((Finset.Icc a b).card : ℝ) - (f γ - f β)| ∂P}) atTop (𝓝 (0 : ℝ)) := by
  intro f
  let b0 : ℝ≥0 := ⟨β.val, le_of_lt β.property.1⟩
  let g0 : ℝ≥0 := ⟨γ.val, le_of_lt γ.property.1⟩
  let μb (n : ℕ) := ∫ z, Real.log (partitionFunction hd b0 (fun j => X j z) n) ∂P
  let μg (n : ℕ) := ∫ z, Real.log (partitionFunction hd g0 (fun j => X j z) n) ∂P
  obtain ⟨Eb, hEbi, hEb0, hEbb, hEblim⟩ := exists_uniform_shifted_log_partition_bound hd b0 ν hexp P X hm hi hl
  obtain ⟨Eg, hEgi, hEg0, hEgb, hEglim⟩ := exists_uniform_shifted_log_partition_bound hd g0 ν hexp P X hm hi hl
  have hX : ∀ j, Integrable (X j) P := integrable_iid_coordinates ν P X hl hexp
  have hMb : Tendsto (fun n : ℕ+ => μb n.val / (n.val : ℝ)) atTop (𝓝 (f β)) := by
    simpa only [μb, b0, originalFiniteFreeEnergy] using
      (LeanPractice.PathOverlap.originalFreeEnergy_spec hd ν hmean hsecond hexp Ω P X hi hl β).1
  have hMg : Tendsto (fun n : ℕ+ => μg n.val / (n.val : ℝ)) atTop (𝓝 (f γ)) := by
    simpa only [μg, g0, originalFiniteFreeEnergy] using
      (LeanPractice.PathOverlap.originalFreeEnergy_spec hd ν hmean hsecond hexp Ω P X hi hl γ).1
  let B (N : ℕ+) := ((∫ z, Eg N z ∂P) / (N.val : ℝ) +
    3 * ((∫ z, Eb N z ∂P) / (N.val : ℝ))) / η
  have hBlim : Tendsto B atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero, add_zero, zero_div] using
      (hEglim.add (hEblim.const_mul 3)).div_const η
  apply tendsto_interval_sSup_zero η hη.2
  · intro N a b ha hab hb
    exact integral_nonneg fun z => abs_nonneg _
  · intro ε hε
    have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
    have hBU := Metric.tendsto_nhds.1 hBlim (ε / 3) hε3
    filter_upwards [hBU,
      eventually_abs_le_of_macroscopic_index (fun n : ℕ+ => μb n.val / (n.val : ℝ))
        (f β) hMb η hη.1 (ε / 3) hε3,
      eventually_abs_le_of_macroscopic_index (fun n : ℕ+ => μg n.val / (n.val : ℝ))
        (f γ) hMg η hη.1 (ε / 3) hε3] with N hBN hβN hγN
    have hBUpp : B N ≤ ε / 3 := by
      rw [Real.dist_eq, sub_zero] at hBN
      exact (le_abs_self (B N)).trans hBN.le
    intro a b ha hab hb hmacro
    have hcard : 0 < (Finset.Icc a b).card := by exact_mod_cast interval_card_pos ha hab hb
    let k : ℕ+ := ⟨(Finset.Icc a b).card, hcard⟩
    have hkb : |μb k.val / (k.val : ℝ) - f β| ≤ ε / 3 := hβN k hmacro
    have hkg : |μg k.val / (k.val : ℝ) - f γ| ≤ ε / 3 := hγN k hmacro
    have hdet : |(μg (Finset.Icc a b).card - μb (Finset.Icc a b).card) /
        ((Finset.Icc a b).card : ℝ) - (f γ - f β)| ≤ ε / 3 + ε / 3 := by
      calc
        _ = |(μg k.val / (k.val : ℝ) - f γ) - (μb k.val / (k.val : ℝ) - f β)| := by
          congr 1
          change (μg (Finset.Icc a b).card - μb (Finset.Icc a b).card) /
            ((Finset.Icc a b).card : ℝ) - (f γ - f β) =
              (μg (Finset.Icc a b).card / ((Finset.Icc a b).card : ℝ) - f γ) -
              (μb (Finset.Icc a b).card / ((Finset.Icc a b).card : ℝ) - f β)
          ring
        _ ≤ _ := abs_sub _ _
        _ ≤ _ := add_le_add hkg hkb
    have hnum : 0 ≤ (∫ z, Eg N z ∂P) + 3 * ∫ z, Eb N z ∂P :=
      add_nonneg (integral_nonneg (hEg0 N))
        (mul_nonneg (by norm_num) (integral_nonneg (hEb0 N)))
    have hNpos : (0 : ℝ) < N.val := Nat.cast_pos.mpr N.property
    have hnorm : ((∫ z, Eg N z ∂P) + 3 * ∫ z, Eb N z ∂P) /
        ((Finset.Icc a b).card : ℝ) ≤ B N := by
      calc
        _ ≤ ((∫ z, Eg N z ∂P) + 3 * ∫ z, Eb N z ∂P) / (η * (N.val : ℝ)) :=
          div_le_div_of_nonneg_left hnum (mul_pos hη.1 hNpos) hmacro
        _ = _ := by dsimp only [B]; field_simp
    calc
      _ ≤ ((∫ z, Eg N z ∂P) + 3 * ∫ z, Eb N z ∂P) / ((Finset.Icc a b).card : ℝ) +
          |(μg (Finset.Icc a b).card - μb (Finset.Icc a b).card) /
            ((Finset.Icc a b).card : ℝ) - (f γ - f β)| :=
        integral_interval_log_ratio_error_le hd b0 g0 t hγ P X hX a b ha hab hb μb μg
          (Eb N) (Eg N) (hEbi N) (hEgi N) (hEbb N) (hEgb N) (f γ - f β)
      _ ≤ B N + (ε / 3 + ε / 3) := add_le_add hnorm hdet
      _ ≤ ε := by linarith only [hBUpp]

end
end LeanPractice.PathOverlap.Internal
