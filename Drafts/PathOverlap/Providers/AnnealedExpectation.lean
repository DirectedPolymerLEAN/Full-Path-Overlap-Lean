module

public import LeanPractice.PathOverlap.Frozen.Revised.AnnealedFreeEnergy
public import LeanPractice.PathOverlap.Frozen.Revised.PartitionFunction
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

import Mathlib.Probability.Independence.Integration
import LeanPractice.PathOverlap.Internal.FinitePartition
import LeanPractice.PathOverlap.Internal.IIDMeasurableVersions

open MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem lintegral_partitionFunction_and_annealedFreeEnergy : (
∀ (d : ℕ) (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (β : ℝ≥0) (_hβ : 0 < β) (N : ℕ) (_hN : 0 < N),
  let EZ := ∫⁻ z, ENNReal.ofReal (partitionFunction hd β (fun j => ω j z) N) ∂P
  EZ = exponentialMoment ν β ^ N ∧
    (((N : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log EZ = annealedFreeEnergy ν β ∧
    ⊥ < annealedFreeEnergy ν β
) := by
  intro d hd ν _ Ω _ P _ ω hi hl β _ N hN
  obtain ⟨X, hm, hx, hdistr, hae⟩ := exists_measurable_iid_versions P ν ω hi hl
  let G (y : ℝ) := ENNReal.ofReal (Real.exp ((β : ℝ) * y))
  have hmG : Measurable G := ((measurable_id'.const_mul (β : ℝ)).exp).ennreal_ofReal
  have hp : 0 < exponentialMoment ν β := by
    change 0 < ∫⁻ y, G y ∂ν
    rw [lintegral_pos_iff_support hmG]
    have hu : Function.support G = Set.univ :=
      Set.eq_univ_of_forall fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rw [hu, measure_univ]
    exact zero_lt_one
  let W (s : WalkSteps d N) (z : Ω) :=
    ENNReal.ofReal (polymerPathWeight hd β (fun j => X j z) s)
  have hW (s : WalkSteps d N) : Measurable (W s) :=
    (measurable_polymerPathWeight hd β hm s).ennreal_ofReal
  have weight (s : WalkSteps d N) :
      ∫⁻ z, W s z ∂P = exponentialMoment ν β ^ N := by
    let j (k : ↥(Finset.Icc (1 : ℕ) N)) : ℕ+ × LatticeSite d :=
      (⟨k.val, (Finset.mem_Icc.mp k.property).1⟩,
        walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)
    have hj : Function.Injective j := by
      intro k l h
      exact Subtype.ext (congrArg (fun v : ℕ+ × LatticeSite d => v.1.val) h)
    let Y (k : ↥(Finset.Icc (1 : ℕ) N)) := G ∘ X (j k)
    have hprod (z : Ω) : W s z = ∏ k, Y k z := by
      unfold W polymerPathWeight
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
      rfl
    have hY : iIndepFun Y P := (hx.precomp hj).comp (fun _ => G) (fun _ => hmG)
    have hy (k : ↥(Finset.Icc (1 : ℕ) N)) :
        (∫⁻ z, Y k z ∂P) = exponentialMoment ν β :=
      ((hdistr (j k)).comp hmG).lintegral_eq
    simp_rw [hprod]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ Y hY
      (fun k => hmG.comp (hm _))]
    simp only [hy, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Nat.card_Icc, Nat.add_sub_cancel]
  have hcard : 0 < (Fintype.card (WalkSteps d N) : ℝ) := by
    rw [card_walkSteps]
    exact pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hd)) N
  have hcard' : (Fintype.card (WalkSteps d N) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.cast_pos.mp hcard).ne'
  let m : ℝ≥0∞ := Fintype.card (WalkSteps d N)
  have hZ : (∫⁻ z, ENNReal.ofReal (partitionFunction hd β (fun j => ω j z) N) ∂P) =
      exponentialMoment ν β ^ N := by
    calc
      _ = ∫⁻ z, (∑ s, W s z) * m⁻¹ ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hae] with z hz
        rw [hz, partitionFunction, ← card_walkSteps d N, ENNReal.ofReal_div_of_pos hcard,
          ENNReal.ofReal_sum_of_nonneg (fun s _ => (polymerPathWeight_pos hd β _ s).le),
          ENNReal.ofReal_natCast, div_eq_mul_inv]
      _ = _ := by
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hcard'),
          lintegral_finsetSum _ (fun s _ => hW s)]
        simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [mul_comm m, ← div_eq_mul_inv, ENNReal.mul_div_cancel_right hcard' (ENNReal.natCast_ne_top _)]
  dsimp only
  refine ⟨hZ, ?_, ENNReal.bot_lt_log_iff.mpr hp⟩
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [hZ, ENNReal.log_pow, ← mul_assoc, ← EReal.coe_natCast, ← EReal.coe_mul,
    inv_mul_cancel₀ hn, EReal.coe_one, one_mul]
  rfl

end
end LeanPractice.PathOverlap.Internal
