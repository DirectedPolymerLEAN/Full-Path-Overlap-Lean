module

public import LeanPractice.PathOverlap.Internal.ClippingApproximation
import Mathlib.Tactic.Linarith

/-! Almost surely only finitely many horizons see a disorder value beyond the cutoff. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal

@[expose] public section

noncomputable def badClippingEvent {Ω : Type*} {d : ℕ}
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (n : ℕ) : Set Ω :=
  ⋃ kx : ↥(Finset.Icc (1 : ℕ) n) × ↥(latticeBox d n),
    {z | (clippingLevel n : ℝ) < |X
      ((⟨kx.1.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Finset.mem_Icc.mp kx.1.property).1⟩ : ℕ+), kx.2.val) z|}

theorem measureReal_badClippingEvent_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] (a : ℝ) (ha : 0 < a)
    (he : Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hl : ∀ j, IdentDistrib (X j) id P ν) (n : ℕ) :
    P.real (badClippingEvent X n) ≤ (n : ℝ) * (2 * (n : ℝ) + 1) ^ d *
      (∫ x : ℝ, Real.exp (a * |x|) ∂ν) * Real.exp (-a * (clippingLevel n : ℝ)) := by
  let J := ↥(Finset.Icc (1 : ℕ) n) × ↥(latticeBox d n)
  let j (kx : J) : ℕ+ × LatticeSite d :=
    (⟨kx.1.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Finset.mem_Icc.mp kx.1.property).1⟩, kx.2.val)
  let C : ℝ := (∫ x : ℝ, Real.exp (a * |x|) ∂ν) * Real.exp (-a * (clippingLevel n : ℝ))
  have hsingle (kx : J) : P.real {z | (clippingLevel n : ℝ) < |X (j kx) z|} ≤ C := by
    have hs : MeasurableSet {x : ℝ | (clippingLevel n : ℝ) < |x|} := by
      exact measurableSet_lt measurable_const
        (continuous_abs.measurable : Measurable (fun x : ℝ => |x|))
    have hE : P {z | (clippingLevel n : ℝ) < |X (j kx) z|} =
        ν {x : ℝ | (clippingLevel n : ℝ) < |x|} := (hl (j kx)).measure_mem_eq hs
    have hr : P.real {z | (clippingLevel n : ℝ) < |X (j kx) z|} =
        ν.real {x : ℝ | (clippingLevel n : ℝ) < |x|} := congrArg ENNReal.toReal hE
    exact hr.trans_le (measureReal_abs_gt_le_exp ν a ha he _)
  calc
    _ ≤ ∑ kx : J, P.real {z | (clippingLevel n : ℝ) < |X (j kx) z|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : J, C := Finset.sum_le_sum fun kx _ => hsingle kx
    _ = _ := by
      simp only [J, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, card_latticeBox,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      dsimp only [C]
      ring

theorem summable_measureReal_badClippingEvent {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] (a : ℝ) (ha : 0 < a)
    (he : Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hl : ∀ j, IdentDistrib (X j) id P ν) :
    Summable (fun n : ℕ => P.real (badClippingEvent X n)) := by
  let C : ℝ := (∫ x : ℝ, Real.exp (a * |x|) ∂ν) * (3 : ℝ) ^ d
  have hM : 0 ≤ ∫ x : ℝ, Real.exp (a * |x|) ∂ν :=
    integral_nonneg fun x => (Real.exp_pos _).le
  have hs := (summable_nat_rpow_mul_exp_neg_nat_rpow a (1 / 4) ((d + 1 : ℕ) : ℝ)
    ha (by norm_num)).mul_left C
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hN : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hp : (n : ℝ) * (2 * (n : ℝ) + 1) ^ d ≤ (3 : ℝ) ^ d * (n : ℝ) ^ (d + 1) := by
    have hb : (2 * (n : ℝ) + 1) ^ d ≤ (3 : ℝ) ^ d * (n : ℝ) ^ d := by
      rw [← mul_pow]
      gcongr
      linarith only [hN]
    calc
      _ ≤ (n : ℝ) * ((3 : ℝ) ^ d * (n : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)
      _ = _ := by rw [pow_succ]; ring
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  calc
    _ ≤ (n : ℝ) * (2 * (n : ℝ) + 1) ^ d *
        (∫ x : ℝ, Real.exp (a * |x|) ∂ν) * Real.exp (-a * (clippingLevel n : ℝ)) :=
      measureReal_badClippingEvent_le ν a ha he P X hl n
    _ ≤ ((3 : ℝ) ^ d * (n : ℝ) ^ (d + 1)) *
        (∫ x : ℝ, Real.exp (a * |x|) ∂ν) * Real.exp (-a * (clippingLevel n : ℝ)) := by gcongr
    _ = C * ((n : ℝ) ^ ((d + 1 : ℕ) : ℝ) * Real.exp (-a * (n : ℝ) ^ (1 / 4 : ℝ))) := by
      rw [Real.rpow_natCast, clippingLevel_eq_rpow]
      dsimp only [C]
      ring

theorem ae_eventually_log_partition_average_eq_clipped {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a : ℝ) (ha : 0 < a) (he : Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hl : ∀ j, IdentDistrib (X j) id P ν) :
    ∀ᵐ z ∂P, ∀ᶠ n in atTop,
      Real.log (partitionFunction hd β (fun j => X j z) n) / (n : ℝ) =
        clippedLogPartitionAverage hd β X n z := by
  have htop : (∑' n, P (badClippingEvent X n)) ≠ ∞ := by
    have h := (summable_measureReal_badClippingEvent ν a ha he P X hl).tsum_ofReal_ne_top
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  filter_upwards [ae_eventually_notMem htop] with z hz
  apply hz.mono
  intro n hn
  change Real.log (partitionFunction hd β (fun j => X j z) n) / (n : ℝ) =
    Real.log (partitionFunction hd β (fun j => clampDisorder (clippingLevel n) (X j z)) n) / (n : ℝ)
  apply congrArg (fun q : ℝ => Real.log q / (n : ℝ))
  apply partitionFunction_congr_on_box hd β
  intro k x hx
  apply (clampDisorder_eq _ ?_).symm
  apply le_of_not_gt
  intro hbad
  exact hn (Set.mem_iUnion.mpr ⟨(k, ⟨x, hx⟩), hbad⟩)

end
end LeanPractice.PathOverlap.Internal
