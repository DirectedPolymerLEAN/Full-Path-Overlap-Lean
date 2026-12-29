module

public import LeanPractice.PathOverlap.Internal.ShiftedPartitionFunctions
public import LeanPractice.PathOverlap.Internal.PartitionSegmentRates
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! One nonnegative integrable bound controls polynomially many shifted log
partitions. Its expectation divided by the horizon tends to zero. The proof
uses bounded-layer concentration and an increasing disorder cutoff. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem abs_centered_le_of_clipped_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L G A D : Ω → ℝ) (hL : Integrable L P) (hG : Integrable G P)
    (hD : Integrable D P) (hdom : ∀ z, |L z - G z| ≤ D z)
    (hA : ∀ z, |G z - ∫ w, G w ∂P| ≤ A z) (z : Ω) :
    |L z - ∫ w, L w ∂P| ≤ A z + D z + ∫ w, D w ∂P := by
  have hδ : Integrable (fun z => |L z - G z|) P := (hL.sub hG).abs
  have hm : |(∫ w, G w ∂P) - ∫ w, L w ∂P| ≤ ∫ w, D w ∂P := by
    rw [abs_sub_comm]
    calc
      _ = |∫ w, L w - G w ∂P| := congrArg abs (integral_sub hL hG).symm
      _ ≤ ∫ w, |L w - G w| ∂P := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun w => L w - G w)
      _ ≤ _ := integral_mono hδ hD hdom
  calc
    _ = |((L z - G z) + (G z - ∫ w, G w ∂P)) +
        ((∫ w, G w ∂P) - ∫ w, L w ∂P)| := by congr 1; ring
    _ ≤ (|L z - G z| + |G z - ∫ w, G w ∂P|) +
        |(∫ w, G w ∂P) - ∫ w, L w ∂P| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (D z + A z) + ∫ w, D w ∂P := add_le_add (add_le_add (hdom z) (hA z)) hm
    _ = _ := by ring

/-- The bound is chosen as a family before the segment parameters. Its mean
is sublinear for fixed law, dimension and nonnegative coefficient. -/
theorem exists_uniform_shifted_log_partition_bound {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun y : ℝ => Real.exp (a * |y|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hl : ∀ j, IdentDistrib (X j) id P ν) :
    ∃ E : ℕ+ → Ω → ℝ,
      (∀ N, Integrable (E N) P) ∧ (∀ N z, 0 ≤ E N z) ∧
      (∀ (N : ℕ+) (v n : ℕ), v ≤ N.val → n ≤ N.val →
        ∀ x ∈ latticeBox d N.val, ∀ z : Ω,
          |Real.log (partitionFunction hd β (fun j => X (shiftIndex v x j) z) n) -
            ∫ w, Real.log (partitionFunction hd β (fun j => X j w) n) ∂P| ≤ E N z) ∧
      Tendsto (fun N : ℕ+ => (∫ z, E N z ∂P) / (N.val : ℝ)) atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨a, ha, he⟩ := hexp
  have hX : ∀ j, Integrable (X j) P := integrable_iid_coordinates ν P X hl ⟨a, ha, he⟩
  let L (N : ℕ+) (i : PartitionSegmentIndex d N.val) (z : Ω) :=
    Real.log (partitionFunction hd β (fun j => X (shiftIndex i.1.val i.2.2.val j) z) i.2.1.val)
  let G (N : ℕ+) (i : PartitionSegmentIndex d N.val) (z : Ω) :=
    Real.log (partitionFunction hd β
      (fun j => clampDisorder (clippingLevel N.val) (X (shiftIndex i.1.val i.2.2.val j) z)) i.2.1.val)
  let m (n : ℕ) := ∫ z, Real.log (partitionFunction hd β (fun j => X j z) n) ∂P
  let mc (N : ℕ+) (n : ℕ) := ∫ z, Real.log
    (partitionFunction hd β (fun j => clampDisorder (clippingLevel N.val) (X j z)) n) ∂P
  let U (N : ℕ+) (i : PartitionSegmentIndex d N.val) (z : Ω) := G N i z - mc N i.2.1.val
  let u (N : ℕ+) : ℝ := (clippingLevel N.val : ℝ) / (N.val : ℝ)
  have hu (N : ℕ+) : 0 < u N := div_pos (clippingLevel_pos N.property) (Nat.cast_pos.mpr N.property)
  let A (N : ℕ+) (z : Ω) := finiteExponentialEnvelope (u N) (hu N) (fun i => U N i z)
  let D (N : ℕ+) (z : Ω) := ∑ i : PartitionSegmentIndex d N.val, |L N i z - G N i z|
  let E (N : ℕ+) (z : Ω) := A N z + D N z + ∫ w, D N w ∂P
  have hLi (N : ℕ+) (i : PartitionSegmentIndex d N.val) : Integrable (L N i) P :=
    integrable_shifted_log_partition hd β P X hX i.1.val i.2.1.val i.2.2.val
  have hGi (N : ℕ+) (i : PartitionSegmentIndex d N.val) : Integrable (G N i) P :=
    integrable_clipped_log_partition hd β (fun j z => X (shiftIndex i.1.val i.2.2.val j) z)
      (fun j => hm (shiftIndex i.1.val i.2.2.val j)) i.2.1.val (clippingLevel N.val)
  have hUi (N : ℕ+) (i : PartitionSegmentIndex d N.val) : Integrable (U N i) P :=
    (hGi N i).sub (integrable_const _)
  have hML (N : ℕ+) (i : PartitionSegmentIndex d N.val) : (∫ z, L N i z ∂P) = m i.2.1.val :=
    integral_shifted_log_partition hd β ν P X hi hl i.1.val i.2.1.val i.2.2.val
  have hMG (N : ℕ+) (i : PartitionSegmentIndex d N.val) : (∫ z, G N i z ∂P) = mc N i.2.1.val :=
    integral_shifted_clipped_log_partition hd β ν P X hi hl i.1.val i.2.1.val i.2.2.val (clippingLevel N.val)
  have hSG (N : ℕ+) (i : PartitionSegmentIndex d N.val) :
      HasSubgaussianMGF (U N i) ((i.2.1.val : ℝ≥0) * (2 * β * clippingLevel N.val) ^ 2) P :=
    hasSubgaussianMGF_shifted_clipped_log_partition hd β ν P X hm hi hl i.1.val i.2.2.val (clippingLevel N.val)
  have hmoment (N : ℕ+) (i : PartitionSegmentIndex d N.val) (s : ℝ) (hs : s ^ 2 = (u N) ^ 2) :
      (∫ z, Real.exp (s * U N i z) ∂P) ≤ Real.exp (2 * (β : ℝ) ^ 2) := by
    calc
      _ ≤ Real.exp (((i.2.1.val : ℝ≥0) * (2 * β * clippingLevel N.val) ^ 2 : ℝ≥0) * s ^ 2 / 2) :=
        (hSG N i).mgf_le s
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [hs]
        change (i.2.1.val : ℝ) * (2 * (β : ℝ) * (clippingLevel N.val : ℝ)) ^ 2 *
          ((clippingLevel N.val : ℝ) / (N.val : ℝ)) ^ 2 / 2 ≤ 2 * (β : ℝ) ^ 2
        exact clipped_segment_mgf_exponent_le β N i.2.1.val (Nat.le_of_lt_succ i.2.1.is_lt)
  have hAi (N : ℕ+) : Integrable (A N) P := integrable_finiteExponentialEnvelope (hUi N) (u N) (hu N)
  have hA0 (N : ℕ+) (z : Ω) : 0 ≤ A N z := finiteExponentialEnvelope_nonneg _ _ _
  have hEA (N : ℕ+) : (∫ z, A N z ∂P) ≤
      (Real.log (2 * (Fintype.card (PartitionSegmentIndex d N.val) : ℝ)) + 2 * (β : ℝ) ^ 2) / u N :=
    integral_finiteExponentialEnvelope_le (hUi N) (u N) (hu N) (2 * (β : ℝ) ^ 2)
      (fun i => (hSG N i).integrable_exp_mul (u N))
      (fun i => (hSG N i).integrable_exp_mul (-u N))
      (fun i => hmoment N i (u N) rfl) (fun i => hmoment N i (-u N) (neg_sq _))
  have hδi (N : ℕ+) (i : PartitionSegmentIndex d N.val) :
      Integrable (fun z => |L N i z - G N i z|) P := ((hLi N i).sub (hGi N i)).abs
  have hDi (N : ℕ+) : Integrable (D N) P := integrable_finsetSum _ fun i _ => hδi N i
  have hD0 (N : ℕ+) (z : Ω) : 0 ≤ D N z := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hDdom (N : ℕ+) (i : PartitionSegmentIndex d N.val) (z : Ω) : |L N i z - G N i z| ≤ D N z :=
    Finset.single_le_sum (fun j _ => abs_nonneg (L N j z - G N j z)) (Finset.mem_univ i)
  have hEi (N : ℕ+) : Integrable (E N) P := ((hAi N).add (hDi N)).add (integrable_const _)
  have hE0 (N : ℕ+) (z : Ω) : 0 ≤ E N z :=
    add_nonneg (add_nonneg (hA0 N z) (hD0 N z)) (integral_nonneg (hD0 N))
  have hpoint (N : ℕ+) (i : PartitionSegmentIndex d N.val) (z : Ω) :
      |L N i z - m i.2.1.val| ≤ E N z := by
    have h := abs_centered_le_of_clipped_bound P (L N i) (G N i) (A N) (D N)
      (hLi N i) (hGi N i) (hDi N) (hDdom N i) (fun w => by
        rw [hMG N i]
        exact abs_le_finiteExponentialEnvelope (u N) (hu N) (fun j => U N j w) i) z
    rw [hML N i] at h
    exact h
  let C : ℝ := (2 / a) * ∫ y : ℝ, Real.exp (a * |y|) ∂ν
  have hC : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun y => Real.exp_nonneg _)
  have hδbound (N : ℕ+) (i : PartitionSegmentIndex d N.val) :
      (∫ z, |L N i z - G N i z| ∂P) ≤ (β : ℝ) * (N.val : ℝ) *
        (2 * (N.val : ℝ) + 1) ^ d * C * Real.exp (-(a / 2) * (clippingLevel N.val : ℝ)) := by
    have h := integral_shifted_log_partition_clipping_le hd β ν a ha he P X hm hl
      i.1.val i.2.1.val i.2.2.val (clippingLevel N.val)
    apply h.trans
    have hn : (i.2.1.val : ℝ) ≤ N.val := by exact_mod_cast Nat.le_of_lt_succ i.2.1.is_lt
    change (β : ℝ) * (i.2.1.val : ℝ) * (2 * (i.2.1.val : ℝ) + 1) ^ d * C * _ ≤ _
    gcongr
  have hED (N : ℕ+) : (∫ z, D N z ∂P) / (N.val : ℝ) ≤
      ((β : ℝ) * C) * ((Fintype.card (PartitionSegmentIndex d N.val) : ℝ) *
        (2 * (N.val : ℝ) + 1) ^ d * Real.exp (-(a / 2) * (clippingLevel N.val : ℝ))) := by
    have hb : (∫ z, D N z ∂P) ≤ (Fintype.card (PartitionSegmentIndex d N.val) : ℝ) *
        ((β : ℝ) * (N.val : ℝ) * (2 * (N.val : ℝ) + 1) ^ d * C *
          Real.exp (-(a / 2) * (clippingLevel N.val : ℝ))) := by
      change (∫ z, ∑ i : PartitionSegmentIndex d N.val, |L N i z - G N i z| ∂P) ≤ _
      rw [integral_finsetSum _ (fun i _ => hδi N i)]
      calc
        _ ≤ ∑ _ : PartitionSegmentIndex d N.val, ((β : ℝ) * (N.val : ℝ) *
          (2 * (N.val : ℝ) + 1) ^ d * C * Real.exp (-(a / 2) * (clippingLevel N.val : ℝ))) :=
          Finset.sum_le_sum fun i _ => hδbound N i
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hN : (0 : ℝ) < N.val := Nat.cast_pos.mpr N.property
    calc
      _ ≤ _ / (N.val : ℝ) := div_le_div_of_nonneg_right hb hN.le
      _ = _ := by field_simp
  have hEAnorm (N : ℕ+) : (∫ z, A N z ∂P) / (N.val : ℝ) ≤
      (Real.log (2 * (Fintype.card (PartitionSegmentIndex d N.val) : ℝ)) + 2 * (β : ℝ) ^ 2) /
        (clippingLevel N.val : ℝ) := by
    have hN : (0 : ℝ) < N.val := Nat.cast_pos.mpr N.property
    have hT : 0 < (clippingLevel N.val : ℝ) := clippingLevel_pos N.property
    calc
      _ ≤ _ / (N.val : ℝ) := div_le_div_of_nonneg_right (hEA N) hN.le
      _ = _ := by dsimp only [u]; field_simp
  have hAlim : Tendsto (fun N : ℕ+ => (∫ z, A N z ∂P) / (N.val : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun N => div_nonneg (integral_nonneg (hA0 N)) (Nat.cast_nonneg _))
      hEAnorm (tendsto_log_card_div_clippingLevel d β)
  have hDlim : Tendsto (fun N : ℕ+ => (∫ z, D N z ∂P) / (N.val : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero (fun N => div_nonneg (integral_nonneg (hD0 N)) (Nat.cast_nonneg _)) hED
    simpa only [mul_zero] using (tendsto_segment_clipping_rate d a ha).const_mul ((β : ℝ) * C)
  have hEeq (N : ℕ+) : (∫ z, E N z ∂P) / (N.val : ℝ) =
      (∫ z, A N z ∂P) / (N.val : ℝ) + 2 * ((∫ z, D N z ∂P) / (N.val : ℝ)) := by
    have hAD : Integrable (fun z => A N z + D N z) P := (hAi N).add (hDi N)
    change (∫ z, (A N z + D N z) + (∫ w, D N w ∂P) ∂P) / (N.val : ℝ) = _
    rw [integral_add hAD (integrable_const _), integral_add (hAi N) (hDi N),
      integral_const, probReal_univ, one_smul]
    ring
  refine ⟨E, hEi, hE0, ?_, ?_⟩
  · intro N v n hv hn x hx z
    let i : PartitionSegmentIndex d N.val := (⟨v, Nat.lt_succ_of_le hv⟩,
      ⟨n, Nat.lt_succ_of_le hn⟩, ⟨x, hx⟩)
    exact hpoint N i z
  · have h := hAlim.add (hDlim.const_mul 2)
    simpa only [mul_zero, add_zero] using h.congr' (Eventually.of_forall fun N => (hEeq N).symm)

end
end LeanPractice.PathOverlap.Internal
