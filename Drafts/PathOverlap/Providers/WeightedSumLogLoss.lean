module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Order.LeftRightNhds
import LeanPractice.PathOverlap.Internal.QuantitativeLoss.Fluctuation
import LeanPractice.PathOverlap.Internal.QuantitativeLoss.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Part A of the quantitative gap argument of 15 December 2026.
For independent positive variables of mean one this bounds the logarithmic
loss by costs that grow at most linearly, without identical laws. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u v

namespace LeanPractice.PathOverlap.Internal
open QuantitativeLoss

public section

theorem weighted_sum_log_loss_le_truncated_quadratic : (
∀ (K : ℝ)
  (ι : Type v) [Countable ι]
  (π : ι → ℝ) (_hπ : ∀ i, 0 ≤ π i) (_hsum : HasSum π (1 : ℝ))
  (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (Y : ι → Ω → ℝ) (_hind : iIndepFun Y P)
  (_hpos : ∀ i, ∀ᵐ z ∂P, 0 < Y i z)
  (_hint : ∀ i, Integrable (Y i) P)
  (_hmean : ∀ i, (∫ z, Y i z ∂P) = 1)
  (_hlog : ∀ i, Integrable (fun z => max 0 (-Real.log (Y i z))) P)
  (_hbound : ∀ i, (∫ z, max 0 (-Real.log (Y i z)) ∂P) ≤ K),
  let X : ι → Ω → ℝ := fun i z => π i * Y i z
  let Z : Ω → ℝ := fun z => ∑' i, X i z
  let cost : ι → ℝ := fun i => ∫ z, (X i z) ^ 2 / (1 + X i z) ∂P
  (∀ᵐ z ∂P, Summable (fun i => X i z) ∧ 0 < Z z) ∧
  (∀ i, Integrable (fun z => (X i z) ^ 2 / (1 + X i z)) P) ∧
  Summable cost ∧ Integrable (fun z => Real.log (Z z)) P ∧
  0 ≤ -(∫ z, Real.log (Z z) ∂P) ∧
  -(∫ z, Real.log (Z z) ∂P) ≤ (6 + 76 * K) * ∑' i, cost i
) := by
  intro K ι _ π hπ hs Ω _ P _ Y hi hp hm he hl hk
  let X : ι → Ω → ℝ := fun i z => π i * Y i z
  let Z : Ω → ℝ := fun z => ∑' i, X i z
  let cost := fun i => ∫ z, truncated (X i z) ∂P
  let B := ∑' i, cost i
  have hpos : ∀ᵐ z ∂P, ∀ i, 0 < Y i z := ae_all_iff.mpr hp
  obtain ⟨hn, hZ, hmean, _⟩ := countable_weighted_sum_properties π hπ hs P Y hm he hpos
  have hsZ : ∀ᵐ z ∂P, HasSum (fun i => π i * Y i z) (Z z) := hn.mono fun _ hz => hz.1
  have hpZ : ∀ᵐ z ∂P, 0 < Z z := hn.mono fun _ hz => hz.2.1
  obtain ⟨hc, hcn, hcs⟩ := cost_properties hπ hs hp hm he
  refine ⟨hn.mono (fun _ hz => ⟨hz.1.summable, hz.2.1⟩), hc, hcs, ?_⟩
  have hfl : (∫ z, fluctuation (Z z) ∂P) ≤ 2 * B :=
    fluctuation_bound hπ hs hi hpos hm he hsZ hZ hpZ hc hcs
  have hcl (i : ι) : cost i ≤ B := hcs.le_tsum i fun j _ => hcn j
  let U : Ω → ℝ := fun z => ∑' i, π i * (negLog (Y i z) * small (Z z - X i z))
  obtain ⟨hu, huInt, huBound⟩ := tail_bound hπ hs hi hpos hm hl hk hsZ hZ hpZ hc hcl hfl
  -- The tangent inequality and the large-sum estimate sandwich the logarithm
  -- between two integrable functions.
  let D := fun z => 3 * fluctuation (Z z) + U z
  let L := fun z => Z z - 1
  have hf := integrable_fluctuation hZ hpZ
  have hd : Integrable D P := (hf.const_mul 3).add huInt
  have hL : Integrable L P := hZ.sub (integrable_const 1)
  have hlo : (fun z => L z - D z) ≤ᵐ[P] (fun z => Real.log (Z z)) := by
    filter_upwards [hpos, hpZ, hsZ, hu] with z hy hz hsum ht
    exact sub_le_comm.mp (loss_le hπ hs hy hz hsum ht)
  have hhi : (fun z => Real.log (Z z)) ≤ᵐ[P] L :=
    hpZ.mono fun _ hz => Real.log_le_sub_one_of_pos hz
  have hlog : Integrable (fun z => Real.log (Z z)) P :=
    integrable_of_le_of_le hZ.aemeasurable.log.aestronglyMeasurable hlo hhi (hL.sub hd) hL
  have hcenter : (∫ z, L z ∂P) = 0 := by
    unfold L
    rw [integral_sub hZ (integrable_const _), hmean]
    simp
  have hD : (∫ z, D z ∂P) ≤ (6 + 76 * K) * B := by
    unfold D
    rw [integral_add (hf.const_mul _) huInt, integral_const_mul]
    calc
      _ ≤ 3 * (2 * B) + K * (76 * B) :=
        add_le_add (mul_le_mul_of_nonneg_left hfl (by norm_num)) huBound
      _ = _ := by ring
  refine ⟨hlog, neg_nonneg.mpr ((integral_mono_ae hlog hL hhi).trans_eq hcenter), ?_⟩
  have hlow := integral_mono_ae (show Integrable (fun z => L z - D z) P from hL.sub hd) hlog hlo
  rw [integral_sub hL hd, hcenter] at hlow
  change -(∫ z, Real.log (Z z) ∂P) ≤ (6 + 76 * K) * B
  linarith only [hlow, hD]

end
end LeanPractice.PathOverlap.Internal
