module
public import LeanPractice.PathOverlap.Frozen.Revised.WeakDisorder
public import LeanPractice.PathOverlap.Frozen.Revised.CriticalInverseTemperature

public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergy

import Drafts.PathOverlap.Frozen.DisorderPhasesAtAdmissibleTemperatures
import Drafts.PathOverlap.Frozen.StrongDisorderFreeEnergyGap
import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergySpec
import LeanPractice.PathOverlap.Internal.CriticalPhase.Dichotomy
import LeanPractice.PathOverlap.Internal.FinitePartition
import LeanPractice.PathOverlap.Internal.LocalFreeEnergy
import LeanPractice.PathOverlap.Internal.TemperatureMonotonicity.MomentContinuity

/-!
At an admissible positive critical point, compare the original free energy
with a chord from the left. We need continuity of the cumulant generating
function only on the closed interval up to that point.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

theorem Internal.weak_disorder_at_critical_inverse_temperature : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (β : ℝ≥0)
  (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
  (_hcrit : (β : ℝ≥0∞) = criticalInverseTemperature hd ν)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P)
  (_hLaw : ∀ j, IdentDistrib (ω j) id P ν),
  WeakDisorder hd ν β hExp P ω ∧
  ∀ hβ : 0 < (β : ℝ),
    normalizedFreeEnergy hd ν hmean hsecond hexp ⟨β, hβ, hExp⟩ = 0
) := by
  intro ν _ hm hs ha d hd β he hcrit Ω _ P _ X hi hl
  by_cases hβ : 0 < (β : ℝ)
  · let b : AdmissibleTemperature ν := ⟨β, hβ, he⟩
    have phase := (disorder_phases_at_admissible_temperatures ν d hd Ω P X hi hl).2
    have iffneg := strong_disorder_iff_normalized_free_energy_neg ν hm hs ha d hd
      b Ω P X hi hl
    have hbelow (t : AdmissibleTemperature ν) (ht : t.val < (β : ℝ)) :
        cgf id ν t.val ≤ originalFreeEnergy hd ν hm hs ha t := by
      let s : ℝ≥0 := ⟨t.val, t.property.1.le⟩
      have hlt : (s : ℝ≥0∞) < criticalInverseTemperature hd ν := by
        rw [← hcrit]
        exact ENNReal.coe_lt_coe.mpr ht
      have hw := (phase s t.property.2).2.1 hlt
      apply sub_nonneg.mp
      exact le_of_not_gt (fun hn => Internal.CriticalPhase.weakDisorder_not_strongDisorder
        hw ((strong_disorder_iff_normalized_free_energy_neg ν hm hs ha d hd t Ω P X hi hl).mpr hn))
    let a := (β : ℝ) / 2
    have ha0 : 0 < a := half_pos hβ
    have hab : a < (β : ℝ) := half_lt_self hβ
    have hI : Icc a (β : ℝ) ⊆ {t : ℝ | 0 < t ∧ t ∈ integrableExpSet id ν} :=
      fun _ ht => ⟨ha0.trans_le ht.1,
        integrable_exp_mul_of_nonneg_of_le he (ha0.le.trans ht.1) ht.2⟩
    let T := Internal.intervalTemperature a (β : ℝ) hab.le hI
    let f (x : ℝ) := originalFreeEnergy hd ν hm hs ha (T x)
    have hc : ConvexOn ℝ (Icc a (β : ℝ)) f :=
      Internal.originalFreeEnergy_convexOn_interval hd ν hm hs ha _ _ hab.le hI
    let t (u : ℝ) := u * a + (1 - u) * (β : ℝ)
    have hu : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    have hmem {u : ℝ} (h : u ∈ Ioo (0 : ℝ) 1) : t u ∈ Ico a (β : ℝ) := by
      dsimp only [t]
      constructor
      · nlinarith [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr hab)]
      · nlinarith [mul_pos h.1 (sub_pos.mpr hab)]
    have ht : Tendsto t (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 (β : ℝ)] (β : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have ht0 : Continuous t := by unfold t; fun_prop
        simpa [t] using ht0.continuousWithinAt
          (s := Ioi (0 : ℝ)) (x := (0 : ℝ)) |>.tendsto
      · exact hu.mono fun u h => ⟨ha0.le.trans (hmem h).1, (hmem h).2.le⟩
    have hlambda := (Internal.continuousOn_cgf_zero_endpoint ν β he
      (β : ℝ) ⟨hβ.le, le_rfl⟩).tendsto.comp ht
    have hline : Tendsto (fun u : ℝ => u * f a + (1 - u) * f β)
        (𝓝[>] (0 : ℝ)) (𝓝 (f β)) := by
      have hcont : Continuous (fun u : ℝ => u * f a + (1 - u) * f β) := by fun_prop
      simpa using (hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    have hb : cgf id ν (β : ℝ) ≤ f β := by
      apply le_of_tendsto_of_tendsto hlambda hline
      filter_upwards [hu] with u h
      obtain ⟨hlo, hhi⟩ := hmem h
      have hval : (T (t u)).val = t u :=
        Internal.intervalTemperature_val a (β : ℝ) hab.le hI ⟨hlo, hhi.le⟩
      have hleft := hbelow (T (t u)) (hval.trans_lt hhi)
      rw [hval] at hleft
      refine hleft.trans ?_
      simpa only [smul_eq_mul] using hc.2 (left_mem_Icc.mpr hab.le)
        (right_mem_Icc.mpr hab.le) h.1.le (sub_nonneg.mpr h.2.le) (by ring)
    have heq : T (β : ℝ) = b :=
      Internal.intervalTemperature_eq a (β : ℝ) hab.le hI b ⟨hab.le, le_rfl⟩
    dsimp only [f] at hb
    rw [heq] at hb
    have hnn : 0 ≤ normalizedFreeEnergy hd ν hm hs ha b := sub_nonneg.mpr hb
    have hw := (phase β he).1.resolve_right (fun hs' => (iffneg.mp hs').not_ge hnn)
    exact ⟨hw, fun _ => le_antisymm
      (normalizedFreeEnergy_spec hd ν hm hs ha Ω P X hi hl b).2.2.2.2.2.2.1 hnn⟩
  · refine ⟨?_, fun hb => (hβ hb).elim⟩
    have hz : β = 0 := Subtype.ext (le_antisymm (not_lt.mp hβ) β.2)
    subst β
    refine Eventually.of_forall (fun z => ⟨1, zero_lt_one, ?_⟩)
    have hN (n : ℕ) : normalizedPartitionFunction hd ν 0 he (fun j => X j z) n = 1 := by
      have hne : (2 * (d : ℝ)) ^ n ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hd.ne'))
      simp only [normalizedPartitionFunction, partitionFunction, polymerPathWeight, NNReal.coe_zero,
        zero_mul, Real.exp_zero, cgf_zero, mul_zero, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, Internal.card_walkSteps, div_self hne]
    simp only [hN]
    exact tendsto_const_nhds
end
end LeanPractice.PathOverlap
