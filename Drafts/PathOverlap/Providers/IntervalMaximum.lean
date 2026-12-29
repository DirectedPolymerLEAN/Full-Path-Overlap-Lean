module

public import LeanPractice.PathOverlap.Frozen.Revised.IntervalPerturbedPartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.OriginalFiniteFreeEnergy
public import Mathlib.Analysis.Real.Sqrt

import LeanPractice.PathOverlap.Internal.IntervalMaximum.SegmentBound
import LeanPractice.PathOverlap.Internal.IntervalMaximum.FiniteFamily
import LeanPractice.PathOverlap.Internal.IntervalPartitionBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 4.2, eq:interval-ratio-L1, with the maximum inside the expectation. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical NNReal
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem expected_max_interval_log_ratio_error_le : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hexp : ∃ c : ℝ, 0 < c ∧ Integrable (fun x : ℝ => Real.exp (c * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (β γ : AdmissibleTemperature ν),
  ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (N : ℕ+),
      let B : ℝ≥0 := ⟨β.val, β.property.1.le⟩
      let f := originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw
      let error : Ω → ℝ := fun z => sSup {q : ℝ |
        ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
          let m : ℕ+ := ⟨(Finset.Icc a b).card,
            Finset.card_pos.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩⟩
          q = |Real.log
            (intervalPerturbedPartitionFunction (N := N.val) hd B
              (fun j => ω j z) a b ha hab hb (γ.val - β.val) /
             partitionFunction hd B (fun j => ω j z) N.val) -
            (m.val : ℝ) * (f m γ - f m β)|}
      Integrable error P ∧
        (∫ z, error z ∂P) ≤ C * Real.sqrt ((N.val : ℝ) * Real.log ((N.val : ℝ) + 1))
) := by
  intro ν _ hexp d hd β γ
  obtain ⟨Cb, hCb, Hb⟩ := IntervalMaximum.exists_segment_bound.{u} ν hexp d hd β
  obtain ⟨Cg, hCg, Hg⟩ := IntervalMaximum.exists_segment_bound.{u} ν hexp d hd γ
  refine ⟨Cg + 3 * Cb, by positivity, ?_⟩
  intro Ω _ P _ ω hi hl N B f error
  obtain ⟨Db, hbi, hbe, hbp⟩ := Hb Ω P ω hi hl N
  obtain ⟨Dg, hgi, hge, hgp⟩ := Hg Ω P ω hi hl N
  let G : ℝ≥0 := ⟨γ.val, γ.property.1.le⟩
  let t := γ.val - β.val
  have hγ : (G : ℝ) = (B : ℝ) + t := (add_sub_cancel β.val γ.val).symm
  let μ (θ : AdmissibleTemperature ν) (n : ℕ) := ∫ z, Real.log
    (partitionFunction hd ⟨θ.val, θ.property.1.le⟩ (fun j => ω j z) n) ∂P
  have center (m : ℕ+) : (m.val : ℝ) * (f m γ - f m β) = μ γ m.val - μ β m.val := by
    have hm : (0 : ℝ) < m.val := Nat.cast_pos.mpr m.property
    change (m.val : ℝ) * (μ γ m.val / m.val - μ β m.val / m.val) = _
    rw [mul_sub, mul_div_cancel₀ _ hm.ne', mul_div_cancel₀ _ hm.ne']
  let g (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val) (z : Ω) :=
    let m : ℕ+ := ⟨(Finset.Icc a b).card,
      Finset.card_pos.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩⟩
    |Real.log (intervalPerturbedPartitionFunction hd B (fun j => ω j z) a b ha hab hb t /
      partitionFunction hd B (fun j => ω j z) N.val) - (m.val : ℝ) * (f m γ - f m β)|
  have hmax : Integrable error P ∧ ∀ z, error z ≤ Dg z + 3 * Db z := by
    apply IntervalMaximum.interval_maximum_spec P N g (fun z => Dg z + 3 * Db z)
    · intro a b ha hab hb
      let m : ℕ+ := ⟨(Finset.Icc a b).card,
        Finset.card_pos.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩⟩
      have hω := integrable_iid_coordinates ν P ω hl hexp
      have h₁ := integrable_log_intervalPerturbedPartitionFunction hd P ω hω B a b ha hab hb t
      have h₂ := integrable_log_partitionFunction_of_integrable hd B hω N.val
      refine (((h₁.sub h₂).sub (integrable_const ((m.val : ℝ) * (f m γ - f m β)))).abs).congr ?_
      apply Filter.Eventually.of_forall
      intro z
      simp only [g, m, Pi.sub_apply, Real.log_div
        (intervalPerturbedPartitionFunction_pos hd B (fun j => ω j z) a b ha hab hb t).ne'
        (partitionFunction_pos hd B (fun j => ω j z) N.val).ne']
    · intro a b ha hab hb z
      dsimp only [g]
      rw [center ⟨(Finset.Icc a b).card,
        Finset.card_pos.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩⟩]
      exact abs_interval_log_ratio_sub_means_le hd B G t hγ (fun j => ω j z) a b ha hab hb
        (μ β) (μ γ) (Db z) (Dg z)
        (fun v n hv hn x hx => hbp v n hv hn x hx z)
        (fun v n hv hn x hx => hgp v n hv hn x hx z)
  refine ⟨hmax.1, ?_⟩
  calc
    _ ≤ ∫ z, Dg z + 3 * Db z ∂P :=
      integral_mono hmax.1 (hgi.add (hbi.const_mul 3)) hmax.2
    _ = (∫ z, Dg z ∂P) + 3 * ∫ z, Db z ∂P := by
      rw [integral_add hgi (hbi.const_mul 3), integral_const_mul]
    _ ≤ Cg * Real.sqrt ((N.val : ℝ) * Real.log ((N.val : ℝ) + 1)) +
        3 * (Cb * Real.sqrt ((N.val : ℝ) * Real.log ((N.val : ℝ) + 1))) :=
      add_le_add hge (mul_le_mul_of_nonneg_left hbe (by positivity))
    _ = _ := by ring

end
end LeanPractice.PathOverlap.Internal
