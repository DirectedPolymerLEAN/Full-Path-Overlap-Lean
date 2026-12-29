module

public import LeanPractice.PathOverlap.PolymerModel
import all LeanPractice.PathOverlap.Internal.FreeEnergyOverlapAverage

/-!
Reuse the compression and restoration argument with zero additive error.
This step needs a one-layer bound only at the chosen temperature.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal.NoError
public section
universe u

theorem sum_layer_costs (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (temp : AdmissibleTemperature ν) (B : ℝ)
    (hDefect : ∀ (ι : Type) [Fintype ι] (π : ι → ℝ), (∀ i, 0 ≤ π i) → (∑ i, π i) = 1 →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : ι → Ω → ℝ), iIndepFun Y P →
        (∀ i, IdentDistrib (Y i) (fun x => Real.exp (temp.val * x - cgf id ν temp.val)) P ν) →
        let Z : Ω → ℝ := fun z => ∑ i, π i * Y i z;
        -(∫ z, Real.log (Z z) ∂P) ≤ B * (∫ z, (∑ i, (π i * Y i z / Z z) ^ 2) ∂P))
    (d : ℕ) (hd : 0 < d)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (N : ℕ) (hN : 0 < N) :
    -finiteFreeEnergy hd ν P ω hexp hLaw N temp ≤
      (B / (N : ℝ)) * ∑ i : Fin N, ∫ z,
        fullPathOverlap hd ν temp (fun j => ω j z) (i.val + 1) (Nat.zero_lt_succ i.val) ∂P := by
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
  have hStep (n : ℕ) : L n - L (n + 1) ≤ B * R n := by
    rw [← zero_add (B * R n)]
    apply average_increment hd ν temp hm
    intro k
    have hcomp := expected_log_compression hd ν temp hm hInt hXi hXL k
    refine (sub_le_sub_right hcomp (L (n + 1))).trans
      (expected_log_restoration hd ν temp hm hInt hXi k 0 B ?_)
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
    intro Y Z
    rw [zero_add]
    exact hDefect ι π hπ₀ hπ Ω P _ hi hl
  have hSum (n : ℕ) : -L n ≤ B * ∑ i : Fin n, R i.val := by
    induction n with
    | zero =>
      have h0 : L 0 = 0 := by simp [L, normalizedPartition_zero]
      simp [h0]
    | succ n ih =>
      calc
        -L (n + 1) = -L n + (L n - L (n + 1)) := by ring
        _ ≤ (B * ∑ i : Fin n, R i.val) + B * R n :=
          add_le_add ih (hStep n)
        _ = _ := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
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
    -L N / (N : ℝ) ≤ (B * ∑ i : Fin N, R i.val) / (N : ℝ) :=
      div_le_div_of_nonneg_right (hSum N) hN'.le
    _ = _ := by field_simp

end
end LeanPractice.PathOverlap.Internal.NoError
