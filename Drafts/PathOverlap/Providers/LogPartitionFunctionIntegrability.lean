module

public import LeanPractice.PathOverlap.FreeEnergies
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.NormNum

/-!
# Integrability of the logarithm of the partition function

A finite average of exponential path energies has an integrable logarithm
whenever the finitely many path energies are integrable. The proof controls
both signs of the logarithm by one finite sum of absolute path energies.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal

universe u

public section

/-- The logarithm of a finite average of exponentials is bounded by the sum
of the absolute values of the exponents. -/
private theorem abs_log_mean_exp_le {ι : Type*} [Fintype ι] [Nonempty ι]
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
private theorem integrable_log_mean_exp {α ι : Type*} [MeasurableSpace α]
    {P : Measure α} [Fintype ι] [Nonempty ι] {f : ι → α → ℝ}
    (hf : ∀ i, Integrable (f i) P) :
    Integrable (fun z => Real.log ((∑ i, Real.exp (f i z)) / (Fintype.card ι : ℝ))) P := by
  refine (integrable_finsetSum Finset.univ (fun i _ => (hf i).abs)).mono' ?_ ?_
  · exact ((Finset.aemeasurable_fun_sum Finset.univ (fun i _ => (hf i).aemeasurable.exp)).div_const _
      |>.log |>.aestronglyMeasurable)
  · exact Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using abs_log_mean_exp_le (fun i => f i z)

/-- The absolute exponential moment supplies the first moment used below. -/
private theorem integrable_disorder_id {ν : Measure ℝ}
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    Integrable (id : ℝ → ℝ) ν := by
  obtain ⟨a, ha, h_exp⟩ := hexp
  refine (h_exp.div_const a).mono' aemeasurable_id.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  change |x| ≤ Real.exp (a * |x|) / a
  apply (le_div_iff₀ ha).2
  calc
    |x| * a = a * |x| := mul_comm _ _
    _ ≤ a * |x| + 1 := le_add_of_nonneg_right zero_le_one
    _ ≤ _ := Real.add_one_le_exp _

/-- Apply the finite-average estimate to the physical times 1 through N. -/
private theorem integrable_log_partitionFunction {α : Type*} [MeasurableSpace α]
    {P : Measure α} {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    {ω : (ℕ+ × LatticeSite d) → α → ℝ}
    (hω : ∀ j, Integrable (ω j) P) (N : ℕ) :
    Integrable (fun z => Real.log (partitionFunction hd β (fun j => ω j z) N)) P := by
  let : NeZero d := ⟨hd.ne'⟩
  let f (s : WalkSteps d N) (z : α) : ℝ :=
    (β : ℝ) * ∑ k : ↥(Finset.Icc (1 : ℕ) N),
      ω ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
            (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
        walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2) z
  have hf (s : WalkSteps d N) : Integrable (f s) P :=
    (integrable_finsetSum Finset.univ (fun k _ => hω
      ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
            (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
        walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))).const_mul _
  have hcard : (Fintype.card (WalkSteps d N) : ℝ) = (2 * (d : ℝ)) ^ N := by
    simp only [WalkSteps, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  simpa only [f, partitionFunction, polymerPathWeight, hcard] using
    integrable_log_mean_exp hf

set_option linter.unusedVariables false in
/-- The exact author-approved integrability target, with its full original
premises retained. The finite-path estimate needs only the implied first moment. -/
public theorem log_partition_function_integrable : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (N : ℕ+) (β : AdmissibleTemperature ν),
  Integrable (fun z => Real.log (partitionFunction hd
    (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0)
    (fun j => ω j z) N.val)) P
) := by
  intro ν _ hexp d hd Ω _ P _ ω _hIndep hLaw N β
  have hω (j : ℕ+ × LatticeSite d) : Integrable (ω j) P :=
    (hLaw j).integrable_iff.2 (integrable_disorder_id hexp)
  exact integrable_log_partitionFunction hd
    (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0) hω N.val

end

end LeanPractice.PathOverlap.Internal
