module

public import LeanPractice.PathOverlap.Internal.LowTemperature.FiniteBoxGeometry
public import LeanPractice.PathOverlap.Internal.LowTemperature.TiltedPartitionAverage
public import LeanPractice.PathOverlap.Internal.LowTemperature.WalkExitBounds
import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Tactic

/-! Actual iid tilted partition bounds for the audited dimension-one box route.

This ordinary support consumes the genuine moments at -delta, beta and
beta-delta. Its conditional scalar inequality is supplied later by the proved
cumulant estimate; it is not a premise added to any frozen theorem. The walk
average is the existing full-horizon finite average at physical times 1..N.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal
universe u
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem integral_one_dimensional_box_tilt_mul_partition_le_exit_average
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hβ : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hneg : Integrable (fun x : ℝ => Real.exp (-δ * x)) ν)
    (hshift : Integrable (fun x : ℝ => Real.exp (((β : ℝ) - δ) * x)) ν)
    (hχ : cgf id ν ((β : ℝ) - δ) - cgf id ν (-δ) - cgf id ν (β : ℝ) ≤
      -(β : ℝ) * δ / 2)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite 1) → Ω → ℝ) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N M : ℕ) :
    let A : Finset (ℕ+ × LatticeSite 1) := Finset.univ.image
      (fun q : ↥(Finset.Icc (1 : ℕ) N) × ↥(Finset.Icc (-(M : ℤ)) (M : ℤ)) =>
        ((⟨q.1.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp q.1.property).1⟩ : ℕ+), fun _ : Fin 1 => q.2.val))
    (∫ z, finiteEnvironmentTiltDensity ν (-δ) hneg A (fun j => ω j z) *
      normalizedPartitionFunction Nat.zero_lt_one ν β hβ (fun j => ω j z) N ∂P) ≤
      Real.exp (-(β : ℝ) * (N : ℝ) * δ / 2) +
        (∑ s : WalkSteps 1 N,
          if ∃ k : ↥(Finset.Icc (1 : ℕ) N),
            (M : ℝ) < |(walkPositionAt Nat.zero_lt_one s k.val
              (Finset.mem_Icc.mp k.property).2 0 : ℝ)| then (1 : ℝ) else 0) / 2 ^ N := by
  let A : Finset (ℕ+ × LatticeSite 1) := Finset.univ.image
    (fun q : ↥(Finset.Icc (1 : ℕ) N) × ↥(Finset.Icc (-(M : ℤ)) (M : ℤ)) =>
      ((⟨q.1.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Finset.mem_Icc.mp q.1.property).1⟩ : ℕ+), fun _ : Fin 1 => q.2.val))
  let B : WalkSteps 1 N → Finset (ℕ+ × LatticeSite 1) := fun s => Finset.univ.image
    (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
      ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
        walkPositionAt Nat.zero_lt_one s k.val (Finset.mem_Icc.mp k.property).2))
  let E (s : WalkSteps 1 N) : Prop := ∃ k : ↥(Finset.Icc (1 : ℕ) N),
    (M : ℝ) < |(walkPositionAt Nat.zero_lt_one s k.val
      (Finset.mem_Icc.mp k.property).2 0 : ℝ)|
  let χ : ℝ := cgf id ν ((β : ℝ) - δ) - cgf id ν (-δ) - cgf id ν (β : ℝ)
  have hχ0 : χ ≤ 0 := hχ.trans (by nlinarith only [β.coe_nonneg, hδ])
  have hmix : Integrable (fun x : ℝ => Real.exp (((-δ) + (β : ℝ)) * x)) ν := by
    simpa only [sub_eq_add_neg, add_comm] using hshift
  have hid := integral_finiteEnvironmentTiltDensity_mul_normalizedPartitionFunction
    Nat.zero_lt_one ν β hβ (-δ) hneg hmix P ω hi hLaw A N
  dsimp only at hid
  simp only [Nat.cast_one, mul_one] at hid
  change (∫ z, finiteEnvironmentTiltDensity ν (-δ) hneg A (fun j => ω j z) *
    normalizedPartitionFunction Nat.zero_lt_one ν β hβ (fun j => ω j z) N ∂P) =
      (∑ s : WalkSteps 1 N, Real.exp (((A ∩ B s).card : ℝ) *
        (cgf id ν (-δ + (β : ℝ)) - cgf id ν (-δ) - cgf id ν (β : ℝ)))) /
        2 ^ N at hid
  have hadd : -δ + (β : ℝ) = (β : ℝ) - δ := by ring
  rw [hadd] at hid
  change (∫ z, finiteEnvironmentTiltDensity ν (-δ) hneg A (fun j => ω j z) *
    normalizedPartitionFunction Nat.zero_lt_one ν β hβ (fun j => ω j z) N ∂P) ≤
      Real.exp (-(β : ℝ) * (N : ℝ) * δ / 2) +
        (∑ s : WalkSteps 1 N, if E s then (1 : ℝ) else 0) / 2 ^ N
  have hEach (s : WalkSteps 1 N) : Real.exp (((A ∩ B s).card : ℝ) * χ) ≤
      Real.exp (-(β : ℝ) * (N : ℝ) * δ / 2) + if E s then (1 : ℝ) else 0 := by
    by_cases hs : E s
    · rw [ite_eq_left hs]
      exact (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hχ0)).trans
          (le_add_of_nonneg_left (Real.exp_pos _).le)
    · rw [ite_eq_right hs, add_zero]
      have hcard : (A ∩ B s).card = N :=
        card_physical_path_box_inter_of_not_exit M s hs
      rw [hcard]
      apply Real.exp_le_exp.mpr
      calc
        (N : ℝ) * χ ≤ (N : ℝ) * (-(β : ℝ) * δ / 2) :=
          mul_le_mul_of_nonneg_left hχ (Nat.cast_nonneg N)
        _ = -(β : ℝ) * (N : ℝ) * δ / 2 := by ring
  have hD : 0 < (2 : ℝ) ^ N := pow_pos (by norm_num) _
  have hc : (Fintype.card (WalkSteps 1 N) : ℝ) = (2 : ℝ) ^ N := by
    simpa only [Nat.cast_one, mul_one] using card_walkSteps 1 N
  calc
    _ = (∑ s : WalkSteps 1 N, Real.exp (((A ∩ B s).card : ℝ) * χ)) / 2 ^ N := hid
    _ ≤ (∑ s : WalkSteps 1 N, (Real.exp (-(β : ℝ) * (N : ℝ) * δ / 2) +
        if E s then (1 : ℝ) else 0)) / 2 ^ N :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun s _ => hEach s)) hD.le
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hc, add_div, mul_div_cancel_left₀ _ hD.ne']

theorem integral_one_dimensional_box_tilt_mul_partition_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hβ : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hneg : Integrable (fun x : ℝ => Real.exp (-δ * x)) ν)
    (hshift : Integrable (fun x : ℝ => Real.exp (((β : ℝ) - δ) * x)) ν)
    (hχ : cgf id ν ((β : ℝ) - δ) - cgf id ν (-δ) - cgf id ν (β : ℝ) ≤
      -(β : ℝ) * δ / 2)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite 1) → Ω → ℝ) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ+) (M : ℕ) :
    let A : Finset (ℕ+ × LatticeSite 1) := Finset.univ.image
      (fun q : ↥(Finset.Icc (1 : ℕ) (N : ℕ)) × ↥(Finset.Icc (-(M : ℤ)) (M : ℤ)) =>
        ((⟨q.1.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp q.1.property).1⟩ : ℕ+), fun _ : Fin 1 => q.2.val))
    (∫ z, finiteEnvironmentTiltDensity ν (-δ) hneg A (fun j => ω j z) *
      normalizedPartitionFunction Nat.zero_lt_one ν β hβ (fun j => ω j z) N ∂P) ≤
      Real.exp (-(β : ℝ) * (N : ℝ) * δ / 2) +
        2 * (N : ℝ) * Real.exp (-(M : ℝ) ^ 2 / (2 * (N : ℝ))) := by
  have he := finite_walk_coordinate_exit_le Nat.zero_lt_one N (0 : Fin 1)
    (M : ℝ) (Nat.cast_nonneg M)
  simp only [Nat.cast_one, mul_one] at he
  exact (integral_one_dimensional_box_tilt_mul_partition_le_exit_average
    ν β hβ δ hδ hneg hshift hχ P ω hi hLaw N M).trans (add_le_add le_rfl he)

theorem one_dimensional_box_tilt_integer_scale
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hβ : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite 1) → Ω → ℝ) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (k : ℕ+) :
    let δ : ℝ := 1 / (2 * (k : ℝ) ^ 7)
    let N : ℕ := (k : ℕ) ^ 8
    let M : ℕ := (k : ℕ) ^ 6
    ∀ (hneg : Integrable (fun x : ℝ => Real.exp (-δ * x)) ν)
      (_hshift : Integrable (fun x : ℝ => Real.exp (((β : ℝ) - δ) * x)) ν)
      (_hχ : cgf id ν ((β : ℝ) - δ) - cgf id ν (-δ) - cgf id ν (β : ℝ) ≤
        -(β : ℝ) * δ / 2),
      let A : Finset (ℕ+ × LatticeSite 1) := Finset.univ.image
        (fun q : ↥(Finset.Icc (1 : ℕ) N) × ↥(Finset.Icc (-(M : ℤ)) (M : ℤ)) =>
          ((⟨q.1.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
            (Finset.mem_Icc.mp q.1.property).1⟩ : ℕ+), fun _ : Fin 1 => q.2.val))
      Integrable (fun z => finiteEnvironmentTiltDensity ν (-δ) hneg A (fun j => ω j z) *
        normalizedPartitionFunction Nat.zero_lt_one ν β hβ (fun j => ω j z) N) P ∧
      (∫ z, finiteEnvironmentTiltDensity ν (-δ) hneg A (fun j => ω j z) *
        normalizedPartitionFunction Nat.zero_lt_one ν β hβ (fun j => ω j z) N ∂P) ≤
        Real.exp (-(β : ℝ) * (k : ℝ) / 4) +
          2 * (k : ℝ) ^ 8 * Real.exp (-(k : ℝ) ^ 4 / 2) := by
  dsimp only
  intro hneg hshift hχ
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr k.property
  let N : ℕ+ := ⟨(k : ℕ) ^ 8, pow_pos k.property _⟩
  let M : ℕ := (k : ℕ) ^ 6
  let δ : ℝ := 1 / (2 * (k : ℝ) ^ 7)
  have hmix : Integrable (fun x : ℝ => Real.exp (((-δ) + (β : ℝ)) * x)) ν := by
    simpa only [sub_eq_add_neg, add_comm] using hshift
  constructor
  · exact integrable_finiteEnvironmentTiltDensity_mul_normalizedPartitionFunction
      Nat.zero_lt_one ν β hβ (-δ) hneg hmix P ω hi hLaw _ N
  · have hb := integral_one_dimensional_box_tilt_mul_partition_le
      ν β hβ δ (by positivity) hneg hshift hχ P ω hi hLaw N M
    have hfirst : -(β : ℝ) * (N : ℝ) * δ / 2 = -(β : ℝ) * (k : ℝ) / 4 := by
      change -(β : ℝ) * (((k : ℕ) ^ 8 : ℕ) : ℝ) *
        (1 / (2 * (k : ℝ) ^ 7)) / 2 = _
      rw [Nat.cast_pow]
      field_simp
      ring
    have hlast : -(M : ℝ) ^ 2 / (2 * (N : ℝ)) = -(k : ℝ) ^ 4 / 2 := by
      change -((((k : ℕ) ^ 6 : ℕ) : ℝ) ^ 2) /
        (2 * (((k : ℕ) ^ 8 : ℕ) : ℝ)) = _
      rw [Nat.cast_pow, Nat.cast_pow]
      field_simp
    have hN : (N : ℝ) = (k : ℝ) ^ 8 := by
      change (((k : ℕ) ^ 8 : ℕ) : ℝ) = _
      exact Nat.cast_pow _ _
    rw [hfirst, hlast, hN] at hb
    exact hb

end
end LeanPractice.PathOverlap.Internal.LowTemperature
