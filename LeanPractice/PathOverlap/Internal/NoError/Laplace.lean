module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The lower tail of a weighted sum

The weight exp (t/2 - tZ) majorizes the indicator of Z ≤ 1/2. Retaining the
exponential itself lets us apply Young's inequality with no measurability
assumptions on the individual sample functions beyond integrability.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

namespace LeanPractice.PathOverlap.Internal.NoError
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 := by
  have hpoly : 0 ≤ 1 - x + x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  calc
    1 ≤ (1 - x + x ^ 2) * (x + 1) := by nlinarith [pow_nonneg hx 3]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) hpoly

private theorem integrable_negative_exp {X : Ω → ℝ} (hx : Integrable X P)
    (hp : ∀ᵐ z ∂P, 0 ≤ X z) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun z => Real.exp (-t * X z)) P := by
  apply (integrable_const (1 : ℝ)).mono'
    (hx.aemeasurable.const_mul (-t)).exp.aestronglyMeasurable
  filter_upwards [hp] with z hz
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hz)

private theorem mgf_negative_le {Y : Ω → ℝ} (hp : ∀ᵐ z ∂P, 0 < Y z)
    (hY : Integrable Y P) (hmean : (∫ z, Y z ∂P) = 1)
    {B : ℝ} (hY2 : Integrable (fun z => Y z ^ 2) P) (hB2 : (∫ z, Y z ^ 2 ∂P) ≤ B)
    {a : ℝ} (ha : 0 ≤ a) :
    mgf Y P (-a) ≤ Real.exp (-a + a ^ 2 * B) := by
  have hE := integrable_negative_exp hY (hp.mono fun _ hz => hz.le) ha
  have h₁ : Integrable (fun z => 1 - a * Y z) P :=
    (integrable_const (1 : ℝ)).sub (hY.const_mul a)
  calc
    mgf Y P (-a) ≤ ∫ z, (1 - a * Y z) + a ^ 2 * Y z ^ 2 ∂P := by
      apply integral_mono_ae hE (h₁.add (hY2.const_mul _))
      filter_upwards [hp] with z hz
      simpa only [Pi.add_apply, neg_mul, mul_pow] using exp_neg_le_quadratic (mul_nonneg ha hz.le)
    _ = 1 - a + a ^ 2 * ∫ z, Y z ^ 2 ∂P := by
      rw [integral_add h₁ (hY2.const_mul _),
        integral_sub (integrable_const _) (hY.const_mul a),
        integral_const_mul, integral_const_mul, hmean]
      simp
    _ ≤ (-a + a ^ 2 * B) + 1 := by
      linarith only [mul_le_mul_of_nonneg_left hB2 (sq_nonneg a)]
    _ ≤ _ := Real.add_one_le_exp _

private theorem weighted_mgf_le {n : ℕ} (π : Fin n → ℝ) (hπ₀ : ∀ i, 0 ≤ π i)
    (hπ : (∑ i, π i) = 1) (Y : Fin n → Ω → ℝ) (hi : iIndepFun Y P)
    (hp : ∀ i, ∀ᵐ z ∂P, 0 < Y i z) (hY : ∀ i, Integrable (Y i) P)
    (hmean : ∀ i, (∫ z, Y i z ∂P) = 1) {B : ℝ}
    (hY2 : ∀ i, Integrable (fun z => Y i z ^ 2) P)
    (hB2 : ∀ i, (∫ z, Y i z ^ 2 ∂P) ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    mgf (fun z => ∑ i, π i * Y i z) P (-t) ≤
      Real.exp (-t + t ^ 2 * B * ∑ i, π i ^ 2) := by
  let X (i : Fin n) (z : Ω) := π i * Y i z
  have hind : iIndepFun X P := hi.comp (fun i x => π i * x)
    (fun _ => measurable_const.mul measurable_id)
  have hsum := hind.mgf_sum₀ (fun i => ((hY i).const_mul (π i)).aemeasurable)
    Finset.univ (t := -t)
  have hfun : (fun z => ∑ i, π i * Y i z) = ∑ i, X i := by
    ext z
    simp only [Finset.sum_apply, X]
  rw [hfun, hsum]
  calc
    (∏ i, mgf (X i) P (-t)) ≤ ∏ i, Real.exp (-t * π i + t ^ 2 * B * π i ^ 2) := by
      apply Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg)
      intro i _
      have h := mgf_negative_le (hp i) (hY i) (hmean i) (hY2 i) (hB2 i)
        (mul_nonneg ht (hπ₀ i))
      dsimp only [X]
      rw [mgf_const_mul, show π i * -t = -(t * π i) by ring]
      rw [show -t * π i + t ^ 2 * B * π i ^ 2 = -(t * π i) + (t * π i) ^ 2 * B by ring]
      exact h
    _ = _ := by
      rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hπ, mul_one]

private theorem exp_bound {q B : ℝ} (hq : 0 < q) (hb : 0 < B) :
    let t := 1 / (4 * B * q)
    Real.exp (t / 2) * Real.exp (-t + t ^ 2 * B * q) ≤ (32 * B * q) ^ 2 := by
  intro t
  have hid : t * (4 * B * q) = 1 := by unfold t; field_simp
  have h : Real.exp (-(t / 8)) ≤ 32 * B * q := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have ht : t / 8 ≤ Real.exp (t / 8) := by linarith [Real.add_one_le_exp (t / 8)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (show 0 ≤ 32 * B * q by positivity))
    linarith only [hid]
  rw [← Real.exp_add,
    show t / 2 + (-t + t ^ 2 * B * q) = -(t / 8) + -(t / 8) by
      linarith only [congrArg (fun s : ℝ => t * s) hid],
    Real.exp_add, ← pow_two]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h 2

/-- An integrable exponential dominating the event that the sum is at most one half. -/
public theorem weighted_laplace_bound {n : ℕ} (π : Fin n → ℝ) (hπ₀ : ∀ i, 0 ≤ π i)
    (hπ : (∑ i, π i) = 1) (Y : Fin n → Ω → ℝ) (hi : iIndepFun Y P)
    (hp : ∀ i, ∀ᵐ z ∂P, 0 < Y i z) (hY : ∀ i, Integrable (Y i) P)
    (hmean : ∀ i, (∫ z, Y i z ∂P) = 1) {B : ℝ} (hb : 0 < B)
    (hY2 : ∀ i, Integrable (fun z => Y i z ^ 2) P)
    (hB2 : ∀ i, (∫ z, Y i z ^ 2 ∂P) ≤ B) (hq : 0 < ∑ i, π i ^ 2) :
    let q := ∑ i, π i ^ 2
    let t := 1 / (4 * B * q)
    let Z := fun z => ∑ i, π i * Y i z
    let A := fun z => Real.exp (t / 2) * Real.exp (-t * Z z)
    Integrable A P ∧ (∫ z, A z ∂P) ≤ (32 * B * q) ^ 2 := by
  intro q t Z A
  have ht : 0 < t := by unfold t q; positivity
  have hZ : Integrable Z P := integrable_finsetSum Finset.univ
    (fun i _ => (hY i).const_mul (π i))
  have hpos : ∀ᵐ z ∂P, 0 ≤ Z z := by
    filter_upwards [ae_all_iff.mpr hp] with z hz
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hπ₀ i) (hz i).le
  refine ⟨(integrable_negative_exp hZ hpos ht.le).const_mul _, ?_⟩
  unfold A
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left
    (weighted_mgf_le π hπ₀ hπ Y hi hp hY hmean hY2 hB2 ht.le)
    (Real.exp_pos _).le).trans (exp_bound hq hb)

end LeanPractice.PathOverlap.Internal.NoError
