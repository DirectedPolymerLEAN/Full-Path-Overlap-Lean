module

public import LeanPractice.PathOverlap.Internal.MacroscopicIntervalLimits

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

/-- The exact approved interval limit, transported from the canonical iid
field to every realization in its original public statement. -/
theorem interval_partition_log_ratio_tendsto_free_energy_difference : (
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
  (β : AdmissibleTemperature ν)
  (hβ : β.val ∈ interior (integrableExpSet id ν))
  (t : ℝ) (hpos : 0 < β.val + t)
  (ht : β.val + t ∈ interior (integrableExpSet id ν))
  (η₀ : ℝ) (hη₀ : η₀ ∈ Ioc (0 : ℝ) 1),
  let βt : AdmissibleTemperature ν :=
    ⟨β.val + t, hpos, interior_subset ht⟩
  let f : AdmissibleTemperature ν → ℝ :=
    originalFreeEnergy hd ν hmean hsecond hexp
  Tendsto
    (fun N : ℕ+ => sSup {q : ℝ |
      ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
        η₀ * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧
        q = ∫ z, |Real.log
            (intervalPerturbedPartitionFunction (N := N.val) hd
              (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0)
              (fun j => ω j z) a b ha hab hb t /
            partitionFunction hd (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0)
              (fun j => ω j z) N.val) /
          ((Finset.Icc a b).card : ℝ) - (f βt - f β)| ∂P})
    atTop (𝓝 (0 : ℝ))
) := by
  intro ν _ hmean hsecond hexp d hd Ω _ P _ ω hi hl β _hβ t _hpos _ht η hη
  intro γ f
  let Ω0 := (ℕ+ × LatticeSite d) → ℝ
  let P0 : Measure Ω0 := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let X0 : (ℕ+ × LatticeSite d) → Ω0 → ℝ := fun j z => z j
  have hi0 : iIndepFun X0 P0 := canonical_disorder_iIndepFun d ν
  have hl0 : ∀ j, IdentDistrib (X0 j) id P0 ν := canonical_disorder_identDistrib d ν
  have h0 := interval_log_ratio_limit_of_measurable_iid hd ν hmean hsecond hexp P0 X0
    (fun j => measurable_pi_apply j) hi0 hl0 β γ t rfl η hη
  apply h0.congr'
  exact Eventually.of_forall fun N => by
    apply congrArg sSup
    have hE (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val) :
        (∫ z, |Real.log (intervalPerturbedPartitionFunction hd
          (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) (fun j => X0 j z) a b ha hab hb t /
          partitionFunction hd (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) (fun j => X0 j z) N.val) /
          ((Finset.Icc a b).card : ℝ) - (f γ - f β)| ∂P0) =
        ∫ z, |Real.log (intervalPerturbedPartitionFunction hd
          (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) (fun j => ω j z) a b ha hab hb t /
          partitionFunction hd (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) (fun j => ω j z) N.val) /
          ((Finset.Icc a b).card : ℝ) - (f γ - f β)| ∂P :=
      integral_interval_log_ratio_error_eq_of_iid_law hd ν P0 P X0 ω hi0 hi hl0 hl
        (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) a b ha hab hb t (f γ - f β)
    ext q
    constructor
    · rintro ⟨a, b, ha, hab, hb, hmacro, hq⟩
      exact ⟨a, b, ha, hab, hb, hmacro, hq.trans (hE a b ha hab hb)⟩
    · rintro ⟨a, b, ha, hab, hb, hmacro, hq⟩
      exact ⟨a, b, ha, hab, hb, hmacro, hq.trans (hE a b ha hab hb).symm⟩

end
end LeanPractice.PathOverlap.Internal
