module

public import LeanPractice.PathOverlap.AuxiliaryFiniteVolumeDefinitions
public import LeanPractice.PathOverlap.Internal.FinitePartition
public import Mathlib.Analysis.Calculus.Deriv.Basic

import LeanPractice.PathOverlap.Internal.AuxiliaryModelCompatibility
import LeanPractice.PathOverlap.Internal.AuxiliaryWeightedSumLogDefect
import all LeanPractice.PathOverlap.Internal.FreeEnergyOverlapAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem auxiliary_normalized_free_energy_increment_le_expected_overlap : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (_hmean : (∫ x, x ∂ν) = 0)
    (_hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) (τ : ℝ)
    (_hτ : 0 < τ) (_hτβ : τ < β.val)
    (ε : ℝ) (_hε : 0 < ε),
    ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (hd : 0 < d)
      (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P)
      (hLaw : ∀ j, IdentDistrib (ω j) id P ν),
    let hν : Integrable id ν := Internal.integrable_disorder_id hexp
    let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
    let F : ℕ → ℝ → ℝ := fun n t =>
      if hn : 0 < n then
        auxiliaryNormalizedFiniteFreeEnergy hd ν P ω hν hLaw ⟨n, hn⟩ β t
      else 0
    ∀ (N : ℕ+) (t : ℝ), t ∈ Set.Icc (-τ) τ →
      Integrable (fun z => auxiliaryOverlap hd b (fun j => ω j z) N t) P ∧
      ((N.val : ℝ) - 1) * F (N.val - 1) t - (N.val : ℝ) * F N.val t ≤
        ε + C * (∫ z, auxiliaryOverlap hd b (fun j => ω j z) N t ∂P)
) :=
by
  intro ν _ _hmean hsecond hexp β τ hτ hτβ ε hε
  have hsecondInt : Integrable (fun x : ℝ => x ^ 2) ν := by
    by_contra h
    rw [integral_undef h] at hsecond
    exact zero_ne_one hsecond
  obtain ⟨B, hB, hDefect⟩ :=
    uniform_auxiliary_weight_log_defect_fintype.{u} ν hsecondInt β τ hτ hτβ ε hε
  refine ⟨B, hB, ?_⟩
  intro d hd Ω _ P _ ω hi hl hν b F N t ht
  refine ⟨(auxiliary_overlap_integrable_and_bounds hd ν P ω hl b N t).1, ?_⟩
  let φ : ℝ → ℝ := fun x => β.val * x + t * boundedDisorderObservable x
  let μ := ν.map φ
  have hφ : Measurable φ := (continuous_auxiliary_site_energy β.val t).measurable
  let he := auxiliary_image_law_exponential_moment ν hexp b t
  let γ : AdmissibleTemperature μ :=
    ⟨1, zero_lt_one, auxiliary_image_law_one_mem_integrableExpSet ν β t⟩
  let jshift (j : ℕ × LatticeSite d) : ℕ+ × LatticeSite d :=
    ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2)
  have hshift : Function.Injective jshift := by
    intro i j hij
    apply Prod.ext
    · have heq := congrArg (fun q : ℕ+ × LatticeSite d => q.1.val) hij
      exact Nat.add_right_cancel heq
    · exact congrArg (fun q : ℕ+ × LatticeSite d => q.2) hij
  let ξ (j : ℕ × LatticeSite d) (z : Ω) := φ (ω (jshift j) z)
  have hξi : iIndepFun ξ P := (hi.precomp hshift).comp (fun _ => φ) (fun _ => hφ)
  have hξL (j : ℕ × LatticeSite d) : IdentDistrib (ξ j) id P μ :=
    identDistrib_comp_common_law P ν (ω (jshift j)) (hl _) φ hφ
  let X (j : ℕ × LatticeSite d) := (hξL j).aemeasurable_fst.mk (ξ j)
  have hm (j : ℕ × LatticeSite d) : Measurable (X j) :=
    (hξL j).aemeasurable_fst.measurable_mk
  have hae (j : ℕ × LatticeSite d) : ξ j =ᵐ[P] X j :=
    (hξL j).aemeasurable_fst.ae_eq_mk
  have hX : ∀ᵐ z ∂P, (fun j => ξ j z) = (fun j => X j z) :=
    (ae_all_iff.2 hae).mono fun _ hz => funext hz
  have hXi : iIndepFun X P := iIndepFun.congr hae hξi
  have hXL (j : ℕ × LatticeSite d) : IdentDistrib (X j) id P μ :=
    (IdentDistrib.of_ae_eq (hξL j).aemeasurable_fst (hae j)).symm.trans (hξL j)
  have hInt (j : ℕ × LatticeSite d) : Integrable (X j) P :=
    (hXL j).integrable_iff.2 (integrable_disorder_id he)
  let L (n : ℕ) := ∫ z, Real.log (normalizedPartition hd μ γ (fun j => X j z) n) ∂P
  have hStep (n : ℕ) : L n - L (n + 1) ≤ ε + B *
      (∫ z, fullPathOverlap hd μ γ (fun j => X j z) (n + 1) n.zero_lt_succ ∂P) := by
    apply average_increment hd μ γ hm
    intro k
    have hcomp := expected_log_compression hd μ γ hm hInt hXi hXL k
    refine (sub_le_sub_right hcomp (L (n + 1))).trans
      (expected_log_restoration hd μ γ hm hInt hXi k ε B ?_)
    intro π hπ₀ hπ
    let ι := (layerSites (d := d) k : Set (LatticeSite d))
    let f (i : ι) : ℕ × LatticeSite d := (k.val, i.val)
    have hf : Function.Injective f := fun _ _ heq => Subtype.ext (congrArg Prod.snd heq)
    have hsite : Measurable (siteFactor μ γ) := by unfold siteFactor; fun_prop
    have hYi : iIndepFun (fun (i : ι) z => siteFactor μ γ (X (f i) z)) P :=
      (hXi.precomp hf).comp (fun _ => siteFactor μ γ) (fun _ => hsite)
    have hYL (i : ι) : IdentDistrib (fun z => siteFactor μ γ (X (f i) z))
        (auxiliaryNormalizedWeight ν β t) P ν := by
      have hr := identDistrib_auxiliary_weight_of_image ν β t P (X (f i)) (hXL _)
      have hcgf : cgf id μ 1 = auxiliaryAnnealedFreeEnergy ν β t :=
        cgf_auxiliary_image_law_one ν β t
      simpa only [siteFactor, γ, one_mul, hcgf] using hr
    exact (hDefect t ht ι π hπ₀ hπ Ω P _ hYi hYL).2.2
  have hL (n : ℕ) :
      (∫ z, Real.log (normalizedPartition hd μ γ (fun j => ξ j z) n) ∂P) = L n :=
    integral_congr_ae (hX.mono fun _ hz => congrArg (fun e =>
      Real.log (normalizedPartition hd μ γ e n)) hz)
  have hF (n : ℕ) : (n : ℝ) * F n t = L n := by
    by_cases hn : 0 < n
    · have hmodel := auxiliary_normalized_finite_free_energy_eq_image_pilot
        hd ν hexp P ω hi hl hν ⟨n, hn⟩ β t
      change auxiliaryNormalizedFiniteFreeEnergy hd ν P ω hν hl ⟨n, hn⟩ β t =
        finiteFreeEnergy hd μ P ξ he hξL n γ at hmodel
      change (n : ℝ) *
        (if hn' : 0 < n then auxiliaryNormalizedFiniteFreeEnergy hd ν P ω hν hl ⟨n, hn'⟩ β t
          else 0) = L n
      rw [dite_eq_left hn, hmodel]
      change (n : ℝ) * (if n = 0 then 0 else
        (∫ z, Real.log (normalizedPartition hd μ γ (fun j => ξ j z) n) ∂P) / (n : ℝ)) = L n
      rw [ite_eq_right hn.ne', hL]
      exact mul_div_cancel₀ _ (Nat.cast_pos.2 hn).ne'
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst n
      simp only [Nat.cast_zero, zero_mul]
      simp only [L, normalizedPartition_zero, Real.log_one, integral_zero]
  have hR (n : ℕ) :
      (∫ z, auxiliaryOverlap hd b (fun j => ω j z) ⟨n + 1, n.zero_lt_succ⟩ t ∂P) =
        ∫ z, fullPathOverlap hd μ γ (fun j => X j z) (n + 1) n.zero_lt_succ ∂P := by
    calc
      _ = ∫ z, fullPathOverlap hd μ γ (fun j => ξ j z) (n + 1) n.zero_lt_succ ∂P :=
        integral_congr_ae (Eventually.of_forall fun z =>
          auxiliary_overlap_eq_image_pilot hd ν β t (fun j => ω j z) ⟨n + 1, n.zero_lt_succ⟩)
      _ = _ := integral_congr_ae (hX.mono fun _ hz => congrArg (fun e =>
        fullPathOverlap hd μ γ e (n + 1) n.zero_lt_succ) hz)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero N.property.ne'
  have hN : N = (⟨n + 1, n.zero_lt_succ⟩ : ℕ+) := Subtype.ext hn
  subst N
  change (((n + 1 : ℕ) : ℝ) - 1) * F (n + 1 - 1) t -
    ((n + 1 : ℕ) : ℝ) * F (n + 1) t ≤ _
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [hF n, ← Nat.cast_succ n, hF (n + 1), hR]
  exact hStep n

end
end LeanPractice.PathOverlap.Internal
