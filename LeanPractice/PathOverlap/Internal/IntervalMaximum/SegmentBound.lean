module

public import LeanPractice.PathOverlap.Internal.ShiftedPartitionFunctions
public import LeanPractice.PathOverlap.Internal.PartitionSegmentRates
public import Mathlib.Analysis.Real.Sqrt
import LeanPractice.PathOverlap.Internal.LowTemperature.NearZeroCumulants
import DirectedPolymer.L2AndConcentration
import DirectedPolymer.Frozen.DisorderPhases.PartitionFunctionsEnvironmentShift
import Drafts.PathOverlap.Frozen.LibraryPointToPlanePartitionFunctionComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite-family concentration estimate applied to all starting times,
durations and starting sites needed by the four partition ratios in Section 4.2. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
universe u

namespace LeanPractice.PathOverlap.Internal.IntervalMaximum
public section

theorem log_segment_count_le (d : ℕ) (N : ℕ+) :
    Real.log (2 * (Fintype.card (PartitionSegmentIndex d N.val) : ℝ)) ≤
      ((3 + 2 * d : ℕ) : ℝ) * Real.log ((N.val : ℝ) + 1) := by
  have hN : (1 : ℝ) ≤ N.val := Nat.one_le_cast.mpr N.property
  have hM : (0 : ℝ) < Fintype.card (PartitionSegmentIndex d N.val) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hp : 2 * (Fintype.card (PartitionSegmentIndex d N.val) : ℝ) ≤
      ((N.val : ℝ) + 1) ^ (3 + 2 * d) := by
    rw [card_partitionSegmentIndex]
    push_cast
    calc
      _ ≤ ((N.val : ℝ) + 1) * (((N.val : ℝ) + 1) ^ 2 * (((N.val : ℝ) + 1) ^ 2) ^ d) := by
        gcongr
        · linarith only [hN]
        · nlinarith only [sq_nonneg (N.val : ℝ)]
      _ = _ := by rw [pow_add, pow_mul]; ring
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hp

/-- Select one allowed exponential parameter. The logarithmic term is
positive even for a horizon of one. -/
theorem optimize_segment_estimate (n L K C r y x : ℝ) (hn : 0 < n)
    (hL : 0 < L) (hLn : L ≤ n) (hr : 0 < r) (hy : y ≤ K * L)
    (h : ∀ b : ℝ, 0 < b → b ≤ r → x ≤ y / b + C * n * b) :
    x ≤ (K / r + C * r) * Real.sqrt (n * L) := by
  let t := Real.sqrt (L / n)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hL hn)
  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hn).mpr hLn)
  have hs : n * t = Real.sqrt (n * L) := by
    calc
      _ = Real.sqrt (n ^ 2) * Real.sqrt (L / n) := by rw [Real.sqrt_sq hn.le]
      _ = _ := by
        rw [← Real.sqrt_mul (sq_nonneg n)]
        congr 1
        field_simp
  have he : n * t ^ 2 = L := by
    rw [show t ^ 2 = L / n from Real.sq_sqrt (div_pos hL hn).le, mul_div_cancel₀ _ hn.ne']
  calc
    _ ≤ y / (r * t) + C * n * (r * t) :=
      h (r * t) (mul_pos hr ht) (mul_le_of_le_one_right hr.le ht1)
    _ ≤ K * L / (r * t) + C * n * (r * t) :=
      add_le_add_left (div_le_div_of_nonneg_right hy (mul_pos hr ht).le) _
    _ = _ := by
      rw [← hs, ← he]
      field_simp

/-- Shift the simple symmetric walk and use the certified comparison of its
point-to-plane partition function with the finite walk sum. -/
private theorem shifted_partition_eq (d : ℕ+) (γ : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (v n : ℕ) (x : LatticeSite d) :
    (DirectedPolymer.pointToPlanePartitionFunction
      (DirectedPolymer.simpleSymmetricStepDistribution d)
      (DirectedPolymer.gibbsFactor (d := d) (γ : ℝ) ω)
      v (v + n) (Nat.le_add_right _ _) x).toReal =
    partitionFunction d.property γ (ω ∘ shiftIndex v x) n := by
  have h := (DirectedPolymer.partitionFunctions_environmentShift
    (DirectedPolymer.simpleSymmetricStepDistribution d)
    (γ : ℝ) ω v x 0 n (Nat.zero_le n) 0 0).2
  simp only [add_zero] at h
  rw [← h, library_pointToPlanePartitionFunction_eq_partitionFunction γ]
  exact ENNReal.toReal_ofReal (partitionFunction_pos d.property γ (ω ∘ shiftIndex v x) n).le

/-- A single integrable random bound on all shifted log partition errors.
Only the duration is required to stay below the horizon. -/
theorem exists_segment_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ c : ℝ, 0 < c ∧ Integrable (fun x : ℝ => Real.exp (c * |x|)) ν)
    (d : ℕ) (hd : 0 < d) (θ : AdmissibleTemperature ν) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
        (_hi : iIndepFun ω P) (_hl : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ+),
        let γ : ℝ≥0 := ⟨θ.val, θ.property.1.le⟩
        ∃ D : Ω → ℝ, Integrable D P ∧
          (∫ z, D z ∂P) ≤ A * Real.sqrt ((N.val : ℝ) * Real.log ((N.val : ℝ) + 1)) ∧
          ∀ v n : ℕ, v ≤ N.val → n ≤ N.val → ∀ x ∈ latticeBox d N.val, ∀ z : Ω,
            |Real.log (partitionFunction hd γ (fun j => ω (shiftIndex v x j) z) n) -
              ∫ w, Real.log (partitionFunction hd γ (fun j => ω j w) n) ∂P| ≤ D z := by
  obtain ⟨a, ha, hAbs⟩ := hexp
  let ρ := min 1 (a / θ.val)
  have hθ := θ.property.1
  have hρ : 0 < ρ := lt_min zero_lt_one (div_pos ha hθ)
  have hOpp := LowTemperature.integrable_exp_mul_of_integrable_exp_abs ν
    (t := -ρ * θ.val) hAbs (by
      rw [abs_mul, abs_neg, abs_of_pos hρ, abs_of_pos hθ]
      exact (le_div_iff₀ hθ).mp (min_le_right _ _))
  obtain ⟨C, hC, h⟩ :=
    DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le.{u,0}
      ν θ.val ρ hρ (min_le_left _ _) θ.property.2 hOpp
  refine ⟨((3 + 2 * d : ℕ) : ℝ) / (ρ / 2) + C * (ρ / 2), by positivity, ?_⟩
  intro Ω _ P _ ω hi hl N γ
  let F (i : PartitionSegmentIndex d N.val) (z : Ω) :=
    Real.log (DirectedPolymer.pointToPlanePartitionFunction
      (DirectedPolymer.simpleSymmetricStepDistribution ⟨d, hd⟩)
      (DirectedPolymer.gibbsFactor (d := ⟨d, hd⟩) (γ : ℝ) (fun j => ω j z))
      i.1.val (i.1.val + i.2.1.val) (Nat.le_add_right _ _) i.2.2.val).toReal
  let D (z : Ω) := Finset.univ.sup' Finset.univ_nonempty
    (fun i => |F i z - (∫ w, F i w ∂P)|)
  have hD := h (DirectedPolymer.simpleSymmetricStepDistribution ⟨d, hd⟩) P ω hi hl
    (fun i : PartitionSegmentIndex d N.val => i.1.val)
    (fun i => i.1.val + i.2.1.val) (fun i => Nat.le_add_right _ _)
    (fun i => i.2.2.val) N.val (by
      intro i
      rw [Nat.add_sub_cancel_left]
      exact Nat.le_of_lt_succ i.2.1.isLt)
  refine ⟨D, hD.2.1, ?_, ?_⟩
  · have hn : (0 : ℝ) < N.val := Nat.cast_pos.mpr N.property
    have hl1 : Real.log ((N.val : ℝ) + 1) ≤ N.val := by
      simpa only [add_sub_cancel_right] using
        Real.log_le_sub_one_of_pos (show (0 : ℝ) < N.val + 1 by positivity)
    exact optimize_segment_estimate _ _ _ _ _ _ _ hn
      (Real.log_pos (lt_add_of_pos_left _ hn)) hl1 (half_pos hρ)
      (log_segment_count_le d N) hD.2.2
  · intro v n hv hn x hx z
    let i : PartitionSegmentIndex d N.val :=
      (⟨v, Nat.lt_succ_of_le hv⟩, ⟨n, Nat.lt_succ_of_le hn⟩, ⟨x, hx⟩)
    have hF (w : Ω) : F i w = Real.log
        (partitionFunction hd γ (fun j => ω (shiftIndex v x j) w) n) :=
      congrArg Real.log (shifted_partition_eq ⟨d, hd⟩ γ (fun j => ω j w) v n x)
    have hmean : (∫ w, F i w ∂P) =
        ∫ w, Real.log (partitionFunction hd γ (fun j => ω j w) n) ∂P := by
      simp_rw [hF]
      exact integral_shifted_log_partition hd γ ν P ω hi hl v n x
    rw [← hF z, ← hmean]
    exact Finset.le_sup' (fun j => |F j z - (∫ w, F j w ∂P)|) (Finset.mem_univ i)

end
end LeanPractice.PathOverlap.Internal.IntervalMaximum
