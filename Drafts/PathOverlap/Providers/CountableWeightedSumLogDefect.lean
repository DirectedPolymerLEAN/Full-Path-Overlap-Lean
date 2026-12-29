module

public import LeanPractice.PathOverlap.Internal.CountableWeightedSumApproximation
public import LeanPractice.PathOverlap.Internal.FiniteWeightedSumDefect
public import Mathlib.Probability.Independence.Basic
import Drafts.PathOverlap.Frozen.CountableWeightedSumNormalization
import Drafts.PathOverlap.Frozen.CountableWeightedSumLogIntegrability
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology
set_option linter.unusedVariables false
universe u v
namespace LeanPractice.PathOverlap.Internal

public section

public theorem weighted_sum_log_defect_countable : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
  (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν))
  (ε : ℝ) (hε : 0 < ε),
  ∃ C : ℝ, 0 < C ∧
    ∀ (β : ℝ) (hβ : β ∈ Icc βmin βmax)
      (ι : Type v) [Countable ι]
      (π : ι → ℝ) (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : HasSum π (1 : ℝ))
      (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (Y : ι → Ω → ℝ)
      (hIndep : iIndepFun Y P)
      (hLaw : ∀ i, IdentDistrib (Y i)
        (fun x : ℝ => Real.exp (β * x - cgf id ν β)) P ν),
    let Z : Ω → ℝ := fun z => ∑' i, π i * Y i z
      let q : ι → Ω → ℝ := fun i z => π i * Y i z / Z z
    0 ≤ -(∫ z, Real.log (Z z) ∂P) ∧
    -(∫ z, Real.log (Z z) ∂P) ≤
      ε + C * (∫ z, ∑' i, (q i z) ^ 2 ∂P)
) :=
by
  classical
  intro ν hν hmean hsecond hexp βmin βmax hmin hmax hI ε hε
  obtain ⟨C, hC, hFinite⟩ := finite_weighted_sum_log_defect.{u, v}
    ν hmean hsecond hexp βmin βmax hmin hmax hI ε hε
  refine ⟨C, hC, ?_⟩
  intro β hβ ι hι π hπ hsum Ω mΩ P hP Y hIndep hLaw
  let Z : Ω → ℝ := fun z => ∑' i, π i * Y i z
  let q : ι → Ω → ℝ := fun i z => π i * Y i z / Z z
  have hN := LeanPractice.PathOverlap.weighted_sum_normalization_countable
    ν hmean hsecond hexp βmin βmax hmin hmax hI β hβ ι π hπ hsum Ω P Y hIndep hLaw
  have hLog : Integrable (fun z => Real.log (Z z)) P :=
    LeanPractice.PathOverlap.weighted_sum_log_integrable_countable
      ν hmean hsecond hexp βmin βmax hmin hmax hI β hβ ι π hπ hsum Ω P Y hIndep hLaw
  have hZint : Integrable Z P := hN.2.1
  have hβdom : β ∈ integrableExpSet id ν := interior_subset (hI hβ)
  have hYint (i : ι) : Integrable (Y i) P :=
    (hLaw i).integrable_iff.2 (normalized_exp_integrable ν β hβdom)
  have hYpos : ∀ᵐ z ∂P, ∀ i, 0 < Y i z := by
    apply ae_all_iff.2
    intro i
    exact (hLaw i).symm.ae_mem_snd (t := Ioi 0) measurableSet_Ioi
      (Eventually.of_forall fun x : ℝ => Real.exp_pos (β * x - cgf id ν β))
  have hAE : ∀ᵐ z ∂P, HasSum (fun i => π i * Y i z) (Z z) ∧
      0 < Z z ∧ ∀ i, 0 < Y i z := by
    filter_upwards [hN.1, hYpos] with z hz hpos
    exact ⟨hz.1, hz.2.1, hpos⟩
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_hasSum_one hπ hsum
  have hlogY : Integrable (fun z => Real.log (Y i₀ z)) P :=
    ((hLaw i₀).comp Real.measurable_log).integrable_iff.2
      (integrable_log_normalized_exp ν hsecond β)
  let G : Finset ι → Finset ι := fun F => insert i₀ F
  let mass : Finset ι → ℝ := fun F => ∑ i ∈ G F, π i
  let A : Finset ι → Ω → ℝ := fun F z => (∑ i ∈ G F, π i * Y i z) / mass F
  let R : Finset ι → Ω → ℝ := fun F z =>
    ∑ i ∈ G F, (π i * Y i z / (∑ j ∈ G F, π j * Y j z)) ^ 2
  have hmass (F : Finset ι) : 0 < mass F := hi₀.trans_le
    (Finset.single_le_sum (fun i _ => hπ i) (Finset.mem_insert_self i₀ F))
  have hL : Tendsto (fun F : Finset ι => ∫ z, Real.log (A F z) ∂P)
      atTop (𝓝 (∫ z, Real.log (Z z) ∂P)) :=
    finite_normalized_log_integral_tendsto π hπ hsum P Y hYint Z hZint hAE i₀ hi₀ hlogY
  have hR : Tendsto (fun F : Finset ι => ∫ z, R F z ∂P)
      atTop (𝓝 (∫ z, ∑' i, (q i z) ^ 2 ∂P)) :=
    finite_collision_integral_tendsto π hπ hsum P Y hYint Z hAE i₀ hi₀
  have hfinite (F : Finset ι) :
      -(∫ z, Real.log (A F z) ∂P) ≤ ε + C * (∫ z, R F z ∂P) := by
    have hweights : (∑ i : G F, π i / mass F) = 1 :=
      sum_normalized_finset_weights (G F) π (hmass F)
    have hr := (hFinite β hβ (G F) (fun i => π i / mass F)
      (fun i => div_nonneg (hπ i) (hmass F).le) hweights Ω P (fun i => Y i)
      (hIndep.precomp Subtype.coe_injective) (fun i => hLaw i)).2
    have hlogeq : (∫ z, Real.log (∑ i : G F, (π i / mass F) * Y i z) ∂P) =
        ∫ z, Real.log (A F z) ∂P := integral_congr_ae
      (Eventually.of_forall fun z => congrArg Real.log
        (normalized_weighted_finset_sum (G F) π (fun i => Y i z)))
    have hReq : (∫ z, ∑ i : G F, (((π i / mass F) * Y i z) /
        (∑ j : G F, (π j / mass F) * Y j z)) ^ 2 ∂P) =
        ∫ z, R F z ∂P := by
      apply integral_congr_ae
      filter_upwards [hAE] with z hz
      have hraw := (normalized_finset_weighted_sum_bounds π (fun i => Y i z)
        hπ hsum (Z z) hz.1 hz.2.2 i₀ hi₀ F).2.2.1
      exact normalized_finset_collision (G F) π (fun i => Y i z) (hmass F) hraw
    dsimp only at hr
    rw [hlogeq, hReq] at hr
    exact hr
  have hleft : Tendsto (fun F : Finset ι => -(∫ z, Real.log (A F z) ∂P))
      atTop (𝓝 (-(∫ z, Real.log (Z z) ∂P))) := hL.neg
  have hright : Tendsto (fun F : Finset ι => ε + C * (∫ z, R F z ∂P))
      atTop (𝓝 (ε + C * (∫ z, ∑' i, (q i z) ^ 2 ∂P))) :=
    tendsto_const_nhds.add (hR.const_mul C)
  have hupper : -(∫ z, Real.log (Z z) ∂P) ≤ ε + C * (∫ z, ∑' i, (q i z) ^ 2 ∂P) :=
    le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall hfinite)
  have hlogle : (∫ z, Real.log (Z z) ∂P) ≤ 0 := by
    have hone : (∫ _z : Ω, (1 : ℝ) ∂P) = 1 := by simp
    calc
      (∫ z, Real.log (Z z) ∂P) ≤ ∫ z, Z z - 1 ∂P :=
        integral_mono_ae hLog (hZint.sub (integrable_const 1))
          (hAE.mono fun z hz => Real.log_le_sub_one_of_pos hz.2.1)
      _ = (∫ z, Z z ∂P) - (∫ _z : Ω, (1 : ℝ) ∂P) :=
        integral_sub hZint (integrable_const 1)
      _ = 0 := by rw [hN.2.2.1, hone, sub_self]
  exact ⟨neg_nonneg.mpr hlogle, hupper⟩

end
end LeanPractice.PathOverlap.Internal
