module

public import Drafts.PathOverlap.Frozen.IntervalFreeEnergy
public import LeanPractice.PathOverlap.Internal.FreeEnergyTemperatureShifts
public import LeanPractice.PathOverlap.Internal.IntervalGibbsTails

/-! The path-disorder limits consume the exact certified interval free-energy
theorem and the complete derivative characterization. Only positive actual
temperatures are used; the lower bound uses a negative perturbation. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem path_interval_upper_excess_tendsto {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun X P) (hl : ∀ j, IdentDistrib (X j) id P ν)
    (β : AdmissibleTemperature ν) (hβ : β.val ∈ interior (integrableExpSet id ν))
    (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    let r := originalFreeEnergyRightDerivative hd ν hmean hsecond hexp β hβ
    Tendsto (fun N : ℕ+ => sSup {q : ℝ |
      ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
        η * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧
        q = ∫ z, ∑ s : WalkSteps d N.val,
          polymerPathProbability hd (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) (fun j => X j z) N.val s *
            max (pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s - r - ε) 0 ∂P})
      atTop (𝓝 (0 : ℝ)) := by
  intro r
  let f := originalFreeEnergy hd ν hmean hsecond hexp
  let b0 : ℝ≥0 := ⟨β.val, le_of_lt β.property.1⟩
  have hX : ∀ j, Integrable (X j) P := integrable_iid_coordinates ν P X hl hexp
  obtain ⟨γ, hgt, hint, hsec⟩ := exists_right_temperature_secant_lt hd ν hmean hsecond hexp β hβ
    (ε / 2) (half_pos hε)
  let t := γ.val - β.val
  let v := f γ - f β
  have ht : 0 < t := sub_pos.mpr hgt
  have htemp : β.val + t = γ.val := by dsimp only [t]; ring
  have hpos : 0 < β.val + t := htemp.symm ▸ γ.property.1
  have hti : β.val + t ∈ interior (integrableExpSet id ν) := htemp.symm ▸ hint
  have hγ : (⟨β.val + t, hpos, interior_subset hti⟩ : AdmissibleTemperature ν) = γ :=
    Subtype.ext htemp
  have hvc : v / t ≤ r + ε := by
    change (f γ - f β) / (γ.val - β.val) ≤ r + ε
    linarith only [hsec, hε]
  let err (N : ℕ+) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val) :=
    ∫ z, |Real.log (intervalPerturbedPartitionFunction hd b0 (fun j => X j z) a b ha hab hb t /
      partitionFunction hd b0 (fun j => X j z) N.val) / ((Finset.Icc a b).card : ℝ) - v| ∂P
  let u (N : ℕ+) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val) :=
    ∫ z, ∑ s : WalkSteps d N.val, polymerPathProbability hd b0 (fun j => X j z) N.val s *
      max (pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s - (r + ε)) 0 ∂P
  have hR0 := LeanPractice.PathOverlap.interval_partition_log_ratio_tendsto_free_energy_difference
    ν hmean hsecond hexp d hd Ω P X hi hl β hβ t hpos hti η hη
  have hR : Tendsto (fun N : ℕ+ => sSup {q : ℝ |
      ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
        η * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧ q = err N a b ha hab hb})
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [err, v, b0, hγ] using hR0
  have hu : ∀ N a b ha hab hb, 0 ≤ u N a b ha hab hb := fun N a b ha hab hb =>
    integral_nonneg fun z => Finset.sum_nonneg fun s _ =>
      mul_nonneg (polymerPathProbability_pos hd b0 _ s).le (le_max_right _ _)
  have hbound : ∀ N a b ha hab hb, u N a b ha hab hb ≤ err N a b ha hab hb / t +
      Real.log 2 / (t * ((Finset.Icc a b).card : ℝ)) := fun N a b ha hab hb =>
    integral_polymer_interval_upper_excess_le_ratio_error hd P X hX b0 a b ha hab hb t ht (r + ε) v hvc
  have h := interval_sSup_limit_of_card_bound η hη t ht (Real.log 2) (Real.log_nonneg (by norm_num))
    u err hu hbound hR
  simpa only [u, b0, sub_sub] using h

theorem path_interval_lower_excess_tendsto {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun X P) (hl : ∀ j, IdentDistrib (X j) id P ν)
    (β : AdmissibleTemperature ν) (hβ : β.val ∈ interior (integrableExpSet id ν))
    (f' : ℝ)
    (hquot : Tendsto (fun t : AdmissibleTemperature ν =>
      (originalFreeEnergy hd ν hmean hsecond hexp t - originalFreeEnergy hd ν hmean hsecond hexp β) /
        (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[≠] β.val)) (𝓝 f'))
    (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ+ => sSup {q : ℝ |
      ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
        η * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧
        q = ∫ z, ∑ s : WalkSteps d N.val,
          polymerPathProbability hd (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) (fun j => X j z) N.val s *
            max ((f' - ε) - pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s) 0 ∂P})
      atTop (𝓝 (0 : ℝ)) := by
  let f := originalFreeEnergy hd ν hmean hsecond hexp
  let b0 : ℝ≥0 := ⟨β.val, le_of_lt β.property.1⟩
  have hX : ∀ j, Integrable (X j) P := integrable_iid_coordinates ν P X hl hexp
  obtain ⟨γ, hlt, hint, hsec⟩ := exists_left_temperature_secant_gt hd ν hmean hsecond hexp β hβ
    f' hquot (ε / 2) (half_pos hε)
  let t := β.val - γ.val
  let v := f γ - f β
  have ht : 0 < t := sub_pos.mpr hlt
  have htemp : β.val + -t = γ.val := by dsimp only [t]; ring
  have hpos : 0 < β.val + -t := htemp.symm ▸ γ.property.1
  have hti : β.val + -t ∈ interior (integrableExpSet id ν) := htemp.symm ▸ hint
  have hγ : (⟨β.val + -t, hpos, interior_subset hti⟩ : AdmissibleTemperature ν) = γ :=
    Subtype.ext htemp
  have hneg : γ.val - β.val = -t := by dsimp only [t]; ring
  have hvc : v / t ≤ -(f' - ε) := by
    rw [hneg, div_neg] at hsec
    change (f γ - f β) / t ≤ -(f' - ε)
    linarith only [hsec, hε]
  let err (N : ℕ+) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val) :=
    ∫ z, |Real.log (intervalPerturbedPartitionFunction hd b0 (fun j => X j z) a b ha hab hb (-t) /
      partitionFunction hd b0 (fun j => X j z) N.val) / ((Finset.Icc a b).card : ℝ) - v| ∂P
  let u (N : ℕ+) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val) :=
    ∫ z, ∑ s : WalkSteps d N.val, polymerPathProbability hd b0 (fun j => X j z) N.val s *
      max ((f' - ε) - pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s) 0 ∂P
  have hR0 := LeanPractice.PathOverlap.interval_partition_log_ratio_tendsto_free_energy_difference
    ν hmean hsecond hexp d hd Ω P X hi hl β hβ (-t) hpos hti η hη
  have hR : Tendsto (fun N : ℕ+ => sSup {q : ℝ |
      ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
        η * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧ q = err N a b ha hab hb})
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [err, v, b0, hγ] using hR0
  have hu : ∀ N a b ha hab hb, 0 ≤ u N a b ha hab hb := fun N a b ha hab hb =>
    integral_nonneg fun z => Finset.sum_nonneg fun s _ =>
      mul_nonneg (polymerPathProbability_pos hd b0 _ s).le (le_max_right _ _)
  have hbound : ∀ N a b ha hab hb, u N a b ha hab hb ≤ err N a b ha hab hb / t +
      Real.log 2 / (t * ((Finset.Icc a b).card : ℝ)) := fun N a b ha hab hb =>
    integral_polymer_interval_lower_excess_le_ratio_error hd P X hX b0 a b ha hab hb t ht (f' - ε) v hvc
  have h := interval_sSup_limit_of_card_bound η hη t ht (Real.log 2) (Real.log_nonneg (by norm_num))
    u err hu hbound hR
  simpa only [u, b0] using h

theorem path_interval_deviation_tendsto {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun X P) (hl : ∀ j, IdentDistrib (X j) id P ν)
    (β : AdmissibleTemperature ν) (hβ : β.val ∈ interior (integrableExpSet id ν))
    (f' : ℝ)
    (hquot : Tendsto (fun t : AdmissibleTemperature ν =>
      (originalFreeEnergy hd ν hmean hsecond hexp t - originalFreeEnergy hd ν hmean hsecond hexp β) /
        (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[≠] β.val)) (𝓝 f'))
    (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ+ => sSup {q : ℝ |
      ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
        η * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧
        q = ∫ z, ∑ s : WalkSteps d N.val,
          if ε < |pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s - f'| then
            polymerPathProbability hd (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) (fun j => X j z) N.val s
          else 0 ∂P}) atTop (𝓝 (0 : ℝ)) := by
  let b0 : ℝ≥0 := ⟨β.val, le_of_lt β.property.1⟩
  have hX : ∀ j, Integrable (X j) P := integrable_iid_coordinates ν P X hl hexp
  have heq := originalFreeEnergy_derivative_eq_right hd ν hmean hsecond hexp β hβ f' hquot
  let U (N : ℕ+) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val) :=
    ∫ z, ∑ s : WalkSteps d N.val, polymerPathProbability hd b0 (fun j => X j z) N.val s *
      max (pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s - (f' + ε / 2)) 0 ∂P
  let L (N : ℕ+) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val) :=
    ∫ z, ∑ s : WalkSteps d N.val, polymerPathProbability hd b0 (fun j => X j z) N.val s *
      max ((f' - ε / 2) - pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s) 0 ∂P
  let T (N : ℕ+) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val) :=
    ∫ z, ∑ s : WalkSteps d N.val,
      if ε < |pathIntervalDisorderAverage hd (fun j => X j z) a b ha hab hb s - f'|
      then polymerPathProbability hd b0 (fun j => X j z) N.val s else 0 ∂P
  let A (N : ℕ+) := sSup {q : ℝ |
    ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧ q = U N a b ha hab hb}
  let B (N : ℕ+) := sSup {q : ℝ |
    ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧ q = L N a b ha hab hb}
  have hA : Tendsto A atTop (𝓝 (0 : ℝ)) := by
    have h := path_interval_upper_excess_tendsto hd ν hmean hsecond hexp P X hi hl β hβ η hη
      (ε / 2) (half_pos hε)
    simpa only [A, U, b0, sub_sub, heq] using h
  have hB : Tendsto B atTop (𝓝 (0 : ℝ)) := by
    simpa only [B, L, b0] using
      path_interval_lower_excess_tendsto hd ν hmean hsecond hexp P X hi hl β hβ f' hquot η hη
        (ε / 2) (half_pos hε)
  have hT0 : ∀ N a b ha hab hb, 0 ≤ T N a b ha hab hb := by
    intro N a b ha hab hb
    apply integral_nonneg
    intro z
    apply Finset.sum_nonneg
    intro s _
    split_ifs
    · exact (polymerPathProbability_pos hd b0 _ s).le
    · exact le_rfl
  have hbound (N : ℕ+) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val)
      (hmacro : η * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ)) :
      T N a b ha hab hb ≤ (2 / ε) * (A N + B N) := by
    have h := integral_polymer_interval_deviation_le_excess hd P X hX b0 a b ha hab hb f' ε hε
    exact h.trans (mul_le_mul_of_nonneg_left
      (add_le_add ((interval_value_family_properties N η hη.2 (U N)).2.2 a b ha hab hb hmacro)
        ((interval_value_family_properties N η hη.2 (L N)).2.2 a b ha hab hb hmacro))
      (div_nonneg (by norm_num) hε.le))
  apply squeeze_zero (fun N => interval_sSup_nonneg N η hη.2 (T N) (hT0 N))
    (fun N => interval_sSup_le N η hη.2 (T N) ((2 / ε) * (A N + B N)) (hbound N))
  simpa only [add_zero, mul_zero] using (hA.add hB).const_mul (2 / ε)

end
end LeanPractice.PathOverlap.Internal
