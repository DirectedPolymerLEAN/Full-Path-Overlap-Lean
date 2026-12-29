module

public import LeanPractice.PathOverlap.Internal.NoError.Moments
import LeanPractice.PathOverlap.Internal.NoError.LogLoss
import all LeanPractice.PathOverlap.Internal.WeightedSumLogDefect

/-!
The moment and truncation constants are chosen before the weights,
their number and the probability space. The comparison with the restored
weights is the one in the finite weighted-sum proof.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.NoError
public section
universe u

theorem uniform_layer_cost
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
    (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν))
    (h2 : Integrable (fun x : ℝ => Real.exp ((2 * βmax) * x)) ν) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (β : ℝ), β ∈ Icc βmin βmax →
      ∀ (ι : Type) [Fintype ι] (π : ι → ℝ), (∀ i, 0 ≤ π i) → (∑ i, π i) = 1 →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : ι → Ω → ℝ), iIndepFun Y P →
        (∀ i, IdentDistrib (Y i) (fun x => Real.exp (β * x - cgf id ν β)) P ν) →
        let Z : Ω → ℝ := fun z => ∑ i, π i * Y i z;
        -(∫ z, Real.log (Z z) ∂P) ≤
          B * (∫ z, (∑ i, (π i * Y i z / Z z) ^ 2) ∂P) := by
  obtain ⟨K, _, hlog⟩ :=
    siteWeight_uniform_bounds ν hmean hsecond hexp βmin βmax hmin hmax hI
  obtain ⟨L, hL, huniform⟩ := hlog (1 / 4) (by norm_num)
  obtain ⟨M, hmoment⟩ := normalized_square_bound ν hmean hsecond βmin βmax hmin hI h2
  let B := max 1 (max K M)
  have hB : 1 ≤ B := le_max_left _ _
  have hK : K ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hM : M ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hBp := zero_lt_one.trans_le hB
  have hLp := zero_lt_one.trans_le hL
  let A := 2 * B + 16 * B * (1 + B)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A * (8 * L) ^ 2, by positivity, ?_⟩
  intro β hβ
  have hfin (n : ℕ) (π : Fin n → ℝ) (hπ₀ : ∀ i, 0 ≤ π i) (hπ : (∑ i, π i) = 1)
      (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Y : Fin n → Ω → ℝ) (hYind : iIndepFun Y P)
      (hY : ∀ i, IdentDistrib (Y i) (fun x => Real.exp (β * x - cgf id ν β)) P ν) :
      let Z := fun z => ∑ i, π i * Y i z;
      -(∫ z, Real.log (Z z) ∂P) ≤
        A * (8 * L) ^ 2 * (∫ z, ∑ i, (π i * Y i z / Z z) ^ 2 ∂P) := by
    intro Z
    have hYlaw (i : Fin n) : IdentDistrib (Y i) (siteWeight ν β) P ν := hY i
    have hβdom := interior_subset (hI hβ)
    have hYint (i : Fin n) : Integrable (Y i) P :=
      (hYlaw i).integrable_iff.2 (siteWeight_integrable ν β hβdom)
    have hY₁ (i : Fin n) : (∫ ω, Y i ω ∂P) = 1 :=
      (hYlaw i).integral_eq.trans (siteWeight_integral_eq_one ν β hβdom)
    have hYpos : ∀ᵐ ω ∂P, ∀ i, 0 < Y i ω := by
      apply ae_all_iff.2
      intro i
      exact (hYlaw i).symm.ae_mem_snd (t := Ioi 0) measurableSet_Ioi
        (Eventually.of_forall (siteWeight_pos ν β))
    obtain ⟨hlogint, hlogbound, htrunc_mean⟩ := huniform β hβ
    have hlog_law (i : Fin n) :
        IdentDistrib (fun ω => negLog (Y i ω) ^ 2)
          (fun x => negLog (siteWeight ν β x) ^ 2) P ν :=
      (hYlaw i).comp (measurable_negLog.pow_const 2)
    have htrunc (i : Fin n) : 3 / 4 ≤ ∫ ω, min (Y i ω) L ∂P := by
      have hlaw : IdentDistrib (fun ω => min (Y i ω) L)
          (fun x => min (siteWeight ν β x) L) P ν :=
        (hYlaw i).comp (measurable_id.min measurable_const)
      rw [hlaw.integral_eq]
      exact (by norm_num : (3 / 4 : ℝ) ≤ 1 - 1 / 4).trans htrunc_mean
    obtain ⟨hint, hbound⟩ := hmoment β hβ
    have hsq (i : Fin n) :
        IdentDistrib (fun z => Y i z ^ 2) (fun x => siteWeight ν β x ^ 2) P ν :=
      (hYlaw i).comp (measurable_id.pow_const 2)
    have hloss := weighted_log_loss_le π hπ₀ hπ Y hYind (ae_all_iff.mp hYpos)
      hYint hY₁ B hB (fun i => (hsq i).integrable_iff.2 hint)
      (fun i => (hsq i).integral_eq.le.trans (hbound.trans hM))
      (fun i => (hlog_law i).integrable_iff.2 hlogint)
      (fun i => (hlog_law i).integral_eq.le.trans (hlogbound.trans hK))
    obtain ⟨_, hcompare⟩ :=
      squared_weights_le_expected_restored π hπ₀ hπ Y hYint hY₁ hYpos L hL htrunc
    rw [mul_assoc A]
    exact hloss.trans (mul_le_mul_of_nonneg_left hcompare hA.le)
  intro ι inst π hπ₀ hπ Ω mΩ P hP Y hind hLaw
  let e := (Fintype.equivFin ι).symm
  have hπ' : (∑ j : Fin (Fintype.card ι), π (e j)) = 1 := (e.sum_comp π).trans hπ
  have hZ (z : Ω) :
      (∑ j : Fin (Fintype.card ι), π (e j) * Y (e j) z) = ∑ i, π i * Y i z :=
    e.sum_comp (fun i => π i * Y i z)
  have hr := hfin (Fintype.card ι) (fun j => π (e j)) (fun j => hπ₀ (e j)) hπ'
    Ω P (fun j => Y (e j)) (hind.precomp e.injective) (fun j => hLaw (e j))
  dsimp only at hr ⊢
  simp_rw [hZ] at hr
  convert hr using 2
  apply integral_congr_ae
  exact Eventually.of_forall fun z =>
    (e.sum_comp (fun i => (π i * Y i z / (∑ j, π j * Y j z)) ^ 2)).symm

end
end LeanPractice.PathOverlap.Internal.NoError
