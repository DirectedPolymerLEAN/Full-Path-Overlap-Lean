module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite exponential sums, integrable logarithms, and bounds for positive excess. -/

open MeasureTheory Set Filter
open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal

@[expose] public section

/-- The logarithm of a finite average of exponentials is bounded by the sum
of the absolute values of the exponents. -/
theorem abs_log_mean_exp_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) :
    |Real.log ((∑ i, Real.exp (f i)) / (Fintype.card ι : ℝ))| ≤ ∑ i, |f i| := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  let A : ℝ := ∑ i, |f i|
  have hbound (i : ι) : |f i| ≤ A :=
    Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_univ i)
  have hpos : 0 < (∑ i, Real.exp (f i)) / (Fintype.card ι : ℝ) :=
    div_pos (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty) hc
  have hsum (b : ℝ) : (∑ _ : ι, b) = (Fintype.card ι : ℝ) * b := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [abs_le]
  constructor
  · apply (Real.le_log_iff_exp_le hpos).2
    apply (le_div_iff₀ hc).2
    rw [mul_comm, ← hsum]
    exact Finset.sum_le_sum fun i _ =>
      Real.exp_le_exp.mpr (abs_le.mp (hbound i)).1
  · apply (Real.log_le_iff_le_exp hpos).2
    apply (div_le_iff₀ hc).2
    rw [mul_comm, ← hsum]
    exact Finset.sum_le_sum fun i _ =>
      Real.exp_le_exp.mpr ((le_abs_self (f i)).trans (hbound i))

/-- Integrable exponents suffice; independence and exponential integrability
of the exponentials themselves are not needed for this finite average. -/
theorem integrable_log_mean_exp {α ι : Type*} [MeasurableSpace α]
    {P : Measure α} [Fintype ι] [Nonempty ι] {f : ι → α → ℝ}
    (hf : ∀ i, Integrable (f i) P) :
    Integrable (fun z => Real.log ((∑ i, Real.exp (f i z)) / (Fintype.card ι : ℝ))) P := by
  refine (integrable_finsetSum Finset.univ (fun i _ => (hf i).abs)).mono' ?_ ?_
  · exact ((Finset.aemeasurable_fun_sum Finset.univ (fun i _ => (hf i).aemeasurable.exp)).div_const _
      |>.log |>.aestronglyMeasurable)
  · exact Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using abs_log_mean_exp_le (fun i => f i z)


/-- A finite symmetric exponential sum controls every absolute entry. The
positive scale belongs to the carrier, so division is always legitimate. -/
noncomputable def finiteExponentialEnvelope {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ℝ) (_hu : 0 < u) (x : ι → ℝ) : ℝ :=
  Real.log (∑ i, (Real.exp (u * x i) + Real.exp (-u * x i))) / u

theorem abs_le_finiteExponentialEnvelope {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ℝ) (hu : 0 < u) (x : ι → ℝ) (i : ι) :
    |x i| ≤ finiteExponentialEnvelope u hu x := by
  have hs : 0 < ∑ j, (Real.exp (u * x j) + Real.exp (-u * x j)) :=
    Finset.sum_pos (fun j _ => add_pos (Real.exp_pos _) (Real.exp_pos _))
      Finset.univ_nonempty
  apply (le_div_iff₀ hu).2
  apply (Real.le_log_iff_exp_le hs).2
  have hterm : Real.exp (u * |x i|) ≤ Real.exp (u * x i) + Real.exp (-u * x i) := by
    by_cases hx : 0 ≤ x i
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_neg (not_le.mp hx)]
      simpa only [mul_neg, neg_mul] using
        (le_add_of_nonneg_left (Real.exp_nonneg (u * x i)) :
          Real.exp (-u * x i) ≤ Real.exp (u * x i) + Real.exp (-u * x i))
  rw [mul_comm (|x i|) u]
  exact hterm.trans (Finset.single_le_sum
    (fun j _ => add_nonneg (Real.exp_nonneg (u * x j)) (Real.exp_nonneg (-u * x j))) (Finset.mem_univ i))

theorem finiteExponentialEnvelope_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ℝ) (hu : 0 < u) (x : ι → ℝ) :
    0 ≤ finiteExponentialEnvelope u hu x :=
  (abs_nonneg (x (Classical.arbitrary ι))).trans
    (abs_le_finiteExponentialEnvelope u hu x (Classical.arbitrary ι))

theorem integrable_log_sum_exp {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} (hX : ∀ i, Integrable (X i) P) :
    Integrable (fun z => Real.log (∑ i, Real.exp (X i z))) P := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ((integrable_log_mean_exp hX).add (integrable_const (Real.log (Fintype.card ι : ℝ)))).congr
    (Eventually.of_forall fun z => ?_)
  change Real.log ((∑ i, Real.exp (X i z)) / (Fintype.card ι : ℝ)) +
    Real.log (Fintype.card ι : ℝ) = Real.log (∑ i, Real.exp (X i z))
  rw [Real.log_div (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty).ne' hc.ne']
  exact sub_add_cancel _ _

theorem integrable_finiteExponentialEnvelope {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} (hX : ∀ i, Integrable (X i) P) (u : ℝ) (hu : 0 < u) :
    Integrable (fun z => finiteExponentialEnvelope u hu (fun i => X i z)) P := by
  let Y : ι × Bool → Ω → ℝ := fun ib z => if ib.2 then u * X ib.1 z else -u * X ib.1 z
  have hY : ∀ ib, Integrable (Y ib) P := by
    intro ib
    by_cases h : ib.2 = true
    · simpa only [Y, h, ite_true] using (hX ib.1).const_mul u
    · have hfalse : ib.2 = false := Bool.eq_false_of_not_eq_true h
      simpa only [Y, hfalse, Bool.false_eq_true, ite_false] using (hX ib.1).const_mul (-u)
  convert (integrable_log_sum_exp hY).div_const u using 1
  funext z
  unfold finiteExponentialEnvelope
  congr 2
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Y, Bool.false_eq_true, ite_false, ite_true, Fintype.sum_bool]

/-- A common bound for the positive and negative exponential moments controls
the expectation of the explicit finite envelope. -/
theorem integral_finiteExponentialEnvelope_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} (hX : ∀ i, Integrable (X i) P)
    (u : ℝ) (hu : 0 < u) (M : ℝ)
    (hplus : ∀ i, Integrable (fun z => Real.exp (u * X i z)) P)
    (hminus : ∀ i, Integrable (fun z => Real.exp (-u * X i z)) P)
    (hEplus : ∀ i, (∫ z, Real.exp (u * X i z) ∂P) ≤ Real.exp M)
    (hEminus : ∀ i, (∫ z, Real.exp (-u * X i z) ∂P) ≤ Real.exp M) :
    (∫ z, finiteExponentialEnvelope u hu (fun i => X i z) ∂P) ≤
      (Real.log (2 * (Fintype.card ι : ℝ)) + M) / u := by
  let A (z : Ω) := finiteExponentialEnvelope u hu (fun i => X i z)
  let S (z : Ω) := ∑ i, (Real.exp (u * X i z) + Real.exp (-u * X i z))
  have hSpos (z : Ω) : 0 < S z :=
    Finset.sum_pos (fun i _ => add_pos (Real.exp_pos _) (Real.exp_pos _)) Finset.univ_nonempty
  have hAe (z : Ω) : Real.exp (u * A z) = S z := by
    dsimp only [A, finiteExponentialEnvelope]
    rw [mul_div_cancel₀ _ hu.ne', Real.exp_log (hSpos z)]
  have hpm (i : ι) : Integrable (fun z => Real.exp (u * X i z) + Real.exp (-u * X i z)) P :=
    (hplus i).add (hminus i)
  have hSi : Integrable S P := integrable_finsetSum _ fun i _ => hpm i
  have hAi : Integrable A P := integrable_finiteExponentialEnvelope hX u hu
  have he : Integrable (fun z => Real.exp (u * A z)) P :=
    hSi.congr (Eventually.of_forall fun z => (hAe z).symm)
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Eventually.of_forall fun _ => mem_univ _) (hAi.const_mul u) he
  have hES : (∫ z, S z ∂P) ≤ 2 * (Fintype.card ι : ℝ) * Real.exp M := by
    dsimp only [S]
    rw [integral_finsetSum _ (fun i _ => hpm i)]
    calc
      _ = ∑ i, ((∫ z, Real.exp (u * X i z) ∂P) + ∫ z, Real.exp (-u * X i z) ∂P) :=
        Finset.sum_congr rfl fun i _ => integral_add (hplus i) (hminus i)
      _ ≤ ∑ _ : ι, (Real.exp M + Real.exp M) :=
        Finset.sum_le_sum fun i _ => add_le_add (hEplus i) (hEminus i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hbound : Real.exp (u * ∫ z, A z ∂P) ≤ 2 * (Fintype.card ι : ℝ) * Real.exp M := by
    rw [integral_const_mul] at hj
    exact hj.trans ((integral_congr_ae (Eventually.of_forall hAe)).trans_le hES)
  apply (le_div_iff₀ hu).2
  have hc : 0 < 2 * (Fintype.card ι : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
  have hlog := (Real.le_log_iff_exp_le (mul_pos hc (Real.exp_pos M))).2 hbound
  rw [Real.log_mul hc.ne' (Real.exp_pos M).ne', Real.log_exp] at hlog
  simpa only [mul_comm u] using hlog

/-- If every logarithm is close to one center, any probability mixture has its
logarithm equally close to that center. -/
theorem abs_log_weighted_sum_sub_le {ι : Type*} [Fintype ι]
    (p Z : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hZ : ∀ i, 0 < Z i) (m E : ℝ) (hbound : ∀ i, |Real.log (Z i) - m| ≤ E) :
    |Real.log (∑ i, p i * Z i) - m| ≤ E := by
  have hlo : Real.exp (m - E) ≤ ∑ i, p i * Z i := by
    calc
      _ = ∑ i, p i * Real.exp (m - E) := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (by rw [← Real.exp_log (hZ i)]; exact Real.exp_le_exp.mpr (by
          have h := (abs_le.mp (hbound i)).1; linarith only [h])) (hp i)
  have hhi : (∑ i, p i * Z i) ≤ Real.exp (m + E) := by
    calc
      _ ≤ ∑ i, p i * Real.exp (m + E) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by
          rw [← Real.exp_log (hZ i)]
          exact Real.exp_le_exp.mpr (by
            have h := (abs_le.mp (hbound i)).2; linarith only [h])) (hp i)
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  have hz : 0 < ∑ i, p i * Z i := (Real.exp_pos (m - E)).trans_le hlo
  apply abs_le.mpr
  constructor
  · have h := (Real.le_log_iff_exp_le hz).2 hlo
    linarith only [h]
  · have h := (Real.log_le_iff_le_exp hz).2 hhi
    linarith only [h]

theorem log_one_add_exp_le_max_add_log_two (x : ℝ) :
    Real.log (1 + Real.exp x) ≤ max x 0 + Real.log 2 := by
  apply (Real.log_le_iff_le_exp (add_pos zero_lt_one (Real.exp_pos x))).2
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have h0 : 1 ≤ Real.exp (max x 0) := Real.one_le_exp_iff.mpr (le_max_right x 0)
  have hx : Real.exp x ≤ Real.exp (max x 0) := Real.exp_le_exp.mpr (le_max_left x 0)
  linarith only [h0, hx]

/-- Exponential Jensen bounds the expected positive excess of a finite
observable. Zero probability weights are allowed. -/
theorem weighted_positive_excess_le_log {ι : Type*} [Fintype ι]
    (p x : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (h : ℝ) (hh : 0 < h) (c : ℝ) :
    (∑ i, p i * max (x i - c) 0) ≤
      Real.log (1 + Real.exp (-h * c) * ∑ i, p i * Real.exp (h * x i)) / h := by
  have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := p)
    (p := fun i => h * max (x i - c) 0) (fun i _ => hp i) hsum (fun i _ => mem_univ _)
  simp only [smul_eq_mul] at hj
  have hscale : (∑ i, p i * (h * max (x i - c) 0)) = h * ∑ i, p i * max (x i - c) 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hscale] at hj
  have hpoint (i : ι) : Real.exp (h * max (x i - c) 0) ≤
      1 + Real.exp (-h * c) * Real.exp (h * x i) := by
    by_cases hx : 0 ≤ x i - c
    · rw [max_eq_left hx]
      have he : Real.exp (h * (x i - c)) = Real.exp (-h * c) * Real.exp (h * x i) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      exact le_add_of_nonneg_left zero_le_one
    · rw [max_eq_right (le_of_not_ge hx), mul_zero, Real.exp_zero]
      exact le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  have hsumexp : (∑ i, p i * Real.exp (h * max (x i - c) 0)) ≤
      1 + Real.exp (-h * c) * ∑ i, p i * Real.exp (h * x i) := by
    calc
      _ ≤ ∑ i, p i * (1 + Real.exp (-h * c) * Real.exp (h * x i)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hp i)
      _ = _ := by
        simp_rw [mul_add, mul_one]
        rw [Finset.sum_add_distrib, hsum, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
  have hpos : 0 < 1 + Real.exp (-h * c) * ∑ i, p i * Real.exp (h * x i) :=
    lt_of_lt_of_le (Real.exp_pos _) (hj.trans hsumexp)
  apply (le_div_iff₀ hh).2
  rw [mul_comm]
  exact (Real.le_log_iff_exp_le hpos).2 (hj.trans hsumexp)

theorem weighted_positive_excess_le {ι : Type*} [Fintype ι]
    (p x : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (h : ℝ) (hh : 0 < h) (c : ℝ) :
    (∑ i, p i * max (x i - c) 0) ≤
      max (Real.log (∑ i, p i * Real.exp (h * x i)) / h - c) 0 + Real.log 2 / h := by
  let Z := ∑ i, p i * Real.exp (h * x i)
  have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := p)
    (p := fun i => h * x i) (fun i _ => hp i) hsum (fun i _ => mem_univ _)
  simp only [smul_eq_mul] at hj
  have hZ : 0 < Z := (Real.exp_pos _).trans_le hj
  have he : Real.exp (-h * c) * Z = Real.exp (Real.log Z - h * c) := by
    rw [show Real.log Z - h * c = -h * c + Real.log Z by ring,
      Real.exp_add, Real.exp_log hZ]
  have hm : max (Real.log Z - h * c) 0 / h = max (Real.log Z / h - c) 0 := by
    rw [← max_div_div_right hh.le, zero_div]
    congr 1
    field_simp
  calc
    _ ≤ Real.log (1 + Real.exp (-h * c) * Z) / h :=
      weighted_positive_excess_le_log p x hp hsum h hh c
    _ = Real.log (1 + Real.exp (Real.log Z - h * c)) / h := by rw [he]
    _ ≤ (max (Real.log Z - h * c) 0 + Real.log 2) / h :=
      div_le_div_of_nonneg_right (log_one_add_exp_le_max_add_log_two _) hh.le
    _ = _ := by rw [add_div, hm]

theorem strict_abs_deviation_indicator_le (x c ε : ℝ) (hε : 0 < ε) :
    (if ε < |x - c| then (1 : ℝ) else 0) ≤
      (2 / ε) * (max (x - c - ε / 2) 0 + max (c - x - ε / 2) 0) := by
  by_cases hbad : ε < |x - c|
  · rw [if_pos hbad, div_mul_eq_mul_div]
    apply (le_div_iff₀ hε).2
    by_cases hx : 0 ≤ x - c
    · rw [abs_of_nonneg hx] at hbad
      have h1 := le_max_left (x - c - ε / 2) 0
      have h2 := le_max_right (c - x - ε / 2) 0
      linarith only [hbad, h1, h2]
    · rw [abs_of_neg (not_le.mp hx)] at hbad
      have h1 := le_max_right (x - c - ε / 2) 0
      have h2 := le_max_left (c - x - ε / 2) 0
      linarith only [hbad, h1, h2]
  · rw [if_neg hbad]
    exact mul_nonneg (div_nonneg (by norm_num) hε.le)
      (add_nonneg (le_max_right _ _) (le_max_right _ _))

end
end LeanPractice.PathOverlap.Internal
