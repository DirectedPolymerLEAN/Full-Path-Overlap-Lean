module

public import LeanPractice.PathOverlap.Internal.TerminalTailKernel
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! From a capped second-moment tail bound to a terminal square-root estimate. -/
open MeasureTheory Set
open scoped ENNReal NNReal
namespace LeanPractice.PathOverlap.Internal
public section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem fourth_root_tail_iff (b t : ℝ) (ht : 0 ≤ t) :
    t < Real.sqrt (Real.sqrt b) ↔ t ^ 4 < b := by
  rw [Real.lt_sqrt ht, Real.lt_sqrt (sq_nonneg t)]
  norm_num [← pow_mul]

theorem terminal_sqrt_moment_of_tail_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (X B : Ω → ℝ) (hX : Measurable X) (hB : Measurable B)
    (hB0 : ∀ z, 0 ≤ B z)
    (htail : ∀ a : ℝ, 0 < a →
      P {z | a < X z} ≤ (∫⁻ z, ENNReal.ofReal (min (B z / a ^ 2) 1) ∂P) +
        P {z | a ^ 2 < B z}) :
    (∫⁻ z, ENNReal.ofReal (Real.sqrt (X z)) ∂P) ≤
      3 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (B z))) ∂P) := by
  let K := fun (t : ℝ) (z : Ω) => ENNReal.ofReal (min (B z / t ^ 4) 1)
  let Q := fun t : ℝ => P {z | t < Real.sqrt (Real.sqrt (B z))}
  have hm : Measurable (Function.uncurry K) :=
    (((hB.comp measurable_snd).div (measurable_fst.pow_const 4)).min measurable_const).ennreal_ofReal
  have hKm : Measurable (fun t => ∫⁻ z, K t z ∂P) := hm.lintegral_prod_right
  have hQm : Measurable Q := by
    apply Antitone.measurable
    intro s t hst
    exact measure_mono (fun z hz => hst.trans_lt hz)
  have hfirst : (∫⁻ t : ℝ in Ioi 0, ∫⁻ z, K t z ∂P) ≤
      2 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (B z))) ∂P) := by
    calc
      _ = ∫⁻ z, (∫⁻ t : ℝ in Ioi 0, K t z) ∂P := lintegral_lintegral_swap hm.aemeasurable
      _ ≤ ∫⁻ z, 2 * ENNReal.ofReal (Real.sqrt (Real.sqrt (B z))) ∂P :=
        lintegral_mono (fun z => lintegral_terminal_tail_kernel (B z) (hB0 z))
      _ = _ := lintegral_const_mul' _ _ (by norm_num)
  have hsecond : (∫⁻ t : ℝ in Ioi 0, Q t) =
      ∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (B z))) ∂P :=
    (lintegral_eq_lintegral_meas_lt P (Filter.Eventually.of_forall (fun z => Real.sqrt_nonneg _))
      hB.sqrt.sqrt.aemeasurable).symm
  rw [lintegral_eq_lintegral_meas_lt P
    (Filter.Eventually.of_forall (fun z => Real.sqrt_nonneg _)) hX.sqrt.aemeasurable]
  calc
    _ ≤ ∫⁻ t : ℝ in Ioi 0, ((∫⁻ z, K t z ∂P) + Q t) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      have h := htail (t ^ 2) (sq_pos_of_pos ht)
      have he1 : {z | t < Real.sqrt (X z)} = {z | t ^ 2 < X z} := by
        ext z
        exact Real.lt_sqrt ht.le
      have he2 : {z | (t ^ 2) ^ 2 < B z} = {z | t < Real.sqrt (Real.sqrt (B z))} := by
        ext z
        change (t ^ 2) ^ 2 < B z ↔ t < Real.sqrt (Real.sqrt (B z))
        rw [fourth_root_tail_iff (B z) t ht.le]
        norm_num [← pow_mul]
      rw [he1]
      rw [he2] at h
      simpa only [K, Q, ← pow_mul, show 2 * 2 = 4 from rfl] using h
    _ = (∫⁻ t : ℝ in Ioi 0, ∫⁻ z, K t z ∂P) + ∫⁻ t : ℝ in Ioi 0, Q t :=
      lintegral_add_left hKm _
    _ ≤ 2 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (B z))) ∂P) +
        ∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (B z))) ∂P := by
      rw [hsecond]
      exact add_le_add hfirst le_rfl
    _ = _ := by ring

end
end LeanPractice.PathOverlap.Internal
