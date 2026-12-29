module

public import LeanPractice.PathOverlap.PolymerModel
import all LeanPractice.PathOverlap.Internal.FreeEnergyOverlapAverage

/-! The pilot deletion argument with its constant chosen before dimension and environment. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical
set_option linter.unusedVariables false

namespace LeanPractice.PathOverlap.Internal
public section
universe u

theorem uniform_free_energy_le_overlap_average :
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0)
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
    (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν))
    (ε : ℝ) (hε : 0 < ε),
    ∃ B : ℝ, 0 < B ∧
      ∀ (d : ℕ) (hd : 0 < d)
      (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ × LatticeSite d) → Ω → ℝ)
      (hIndep : iIndepFun ω P)
      (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (β : ℝ) (hβ : β ∈ Icc βmin βmax),
      let temp : AdmissibleTemperature ν :=
        ⟨β, lt_of_lt_of_le hmin hβ.1, interior_subset (hI hβ)⟩
      ∀ (N : ℕ), 0 < N →
        -finiteFreeEnergy hd ν P ω hexp hLaw N temp ≤ ε +
          (B / (N : ℝ)) *
            ∑ i : Fin N, ∫ z,
              fullPathOverlap hd ν temp (fun j => ω j z) (i.val + 1)
                (Nat.zero_lt_succ i.val) ∂P := by
  intro ν hν hmean hsecond hexp βmin βmax hmin hmax hI ε hε
  obtain ⟨B, hB, hDefect⟩ :=
    weighted_sum_log_defect_fintype.{u} ν hmean hsecond hexp βmin βmax hmin hmax hI ε hε
  refine ⟨B, hB, ?_⟩
  intro d hd Ω mΩ P hP ω hIndep hLaw β hβ temp N hN
  -- Replace each coordinate by a measurable version. The index set is countable.
  let X (j : SiteIndex d) := (hLaw j).aemeasurable_fst.mk (ω j)
  have hm (j : SiteIndex d) : Measurable (X j) := (hLaw j).aemeasurable_fst.measurable_mk
  have hae (j : SiteIndex d) : ω j =ᵐ[P] X j := (hLaw j).aemeasurable_fst.ae_eq_mk
  have hX : ∀ᵐ z ∂P, (fun j => ω j z) = (fun j => X j z) :=
    (ae_all_iff.2 hae).mono fun _ hz => funext hz
  have hXi : iIndepFun X P := iIndepFun.congr hae hIndep
  have hXL (j : SiteIndex d) : IdentDistrib (X j) id P ν :=
    (IdentDistrib.of_ae_eq (hLaw j).aemeasurable_fst (hae j)).symm.trans (hLaw j)
  have hInt (j : SiteIndex d) : Integrable (X j) P :=
    (hXL j).integrable_iff.2 (integrable_disorder_id ν hexp)
  let L (n : ℕ) := ∫ z, Real.log (normalizedPartition hd ν temp (fun j => X j z) n) ∂P
  let R (n : ℕ) := ∫ z, fullPathOverlap hd ν temp (fun j => X j z) (n + 1) n.zero_lt_succ ∂P
  have hStep (n : ℕ) : L n - L (n + 1) ≤ ε + B * R n := by
    apply average_increment hd ν temp hm
    intro k
    have hcomp := expected_log_compression hd ν temp hm hInt hXi hXL k
    refine (sub_le_sub_right hcomp (L (n + 1))).trans
      (expected_log_restoration hd ν temp hm hInt hXi k ε B ?_)
    intro π hπ₀ hπ
    let ι := (layerSites (d := d) k : Set (LatticeSite d))
    let f (i : ι) : SiteIndex d := (k.val, i.val)
    have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg Prod.snd he)
    have hsite : Measurable (siteFactor ν temp) := by unfold siteFactor; fun_prop
    have hi : iIndepFun (fun (i : ι) z => siteFactor ν temp (X (f i) z)) P :=
      (hXi.precomp hf).comp (fun _ => siteFactor ν temp) (fun _ => hsite)
    have hl (i : ι) :
        IdentDistrib (fun z => siteFactor ν temp (X (f i) z)) (siteFactor ν temp) P ν :=
      (hXL (f i)).comp hsite
    exact hDefect β hβ ι π hπ₀ hπ Ω P _ hi hl
  have hSum (n : ℕ) : -L n ≤ (n : ℝ) * ε + B * ∑ i : Fin n, R i.val := by
    induction n with
    | zero =>
      have h0 : L 0 = 0 := by simp [L, normalizedPartition_zero]
      simp [h0]
    | succ n ih =>
      calc
        -L (n + 1) = -L n + (L n - L (n + 1)) := by ring
        _ ≤ ((n : ℝ) * ε + B * ∑ i : Fin n, R i.val) + (ε + B * R n) :=
          add_le_add ih (hStep n)
        _ = _ := by
          rw [Fin.sum_univ_castSucc]
          simp only [Nat.cast_succ, Fin.val_castSucc, Fin.val_last]
          ring
  have hL :
      (∫ z, Real.log (normalizedPartition hd ν temp (fun j => ω j z) N) ∂P) = L N :=
    integral_congr_ae (hX.mono fun _ hz => congrArg (fun e =>
      Real.log (normalizedPartition hd ν temp e N)) hz)
  have hR (n : ℕ) :
      (∫ z, fullPathOverlap hd ν temp (fun j => ω j z) (n + 1) n.zero_lt_succ ∂P) = R n :=
    integral_congr_ae (hX.mono fun _ hz => congrArg (fun e =>
      fullPathOverlap hd ν temp e (n + 1) n.zero_lt_succ) hz)
  rw [finiteFreeEnergy, ite_eq_right hN.ne', hL, ← neg_div]
  simp_rw [hR]
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    -L N / (N : ℝ) ≤ ((N : ℝ) * ε + B * ∑ i : Fin N, R i.val) / (N : ℝ) :=
      div_le_div_of_nonneg_right (hSum N) hN'.le
    _ = _ := by field_simp


end
end LeanPractice.PathOverlap.Internal
