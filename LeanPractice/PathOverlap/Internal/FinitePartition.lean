module

public import LeanPractice.PathOverlap.FreeEnergies
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Elementary finite-path identities, measurability and annealed moments. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal

public section

universe u

theorem card_walkSteps (d N : ℕ) :
    (Fintype.card (WalkSteps d N) : ℝ) = (2 * (d : ℝ)) ^ N := by
  simp only [WalkSteps, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_comm]

theorem polymerPathWeight_pos {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) :
    0 < polymerPathWeight hd β η s := Real.exp_pos _

theorem partitionFunction_pos {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (N : ℕ) : 0 < partitionFunction hd β η N := by
  let : NeZero d := ⟨hd.ne'⟩
  exact div_pos (Finset.sum_pos (fun s _ => polymerPathWeight_pos hd β η s)
    Finset.univ_nonempty) (pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hd)) N)

theorem measurable_polymerPathWeight {Ω : Type u} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    {X : (ℕ+ × LatticeSite d) → Ω → ℝ} (hm : ∀ j, Measurable (X j))
    (s : WalkSteps d N) : Measurable (fun z => polymerPathWeight hd β (fun j => X j z) s) := by
  unfold polymerPathWeight
  exact (Finset.measurable_sum _ (fun k _ => hm _)).const_mul _ |>.exp

theorem measurable_partitionFunction {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    {X : (ℕ+ × LatticeSite d) → Ω → ℝ} (hm : ∀ j, Measurable (X j)) (N : ℕ) :
    Measurable (fun z => partitionFunction hd β (fun j => X j z) N) := by
  exact (Finset.measurable_sum _ (fun s _ => measurable_polymerPathWeight hd β hm s)).div_const _

theorem integrable_disorder_id {ν : Measure ℝ}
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

theorem path_mgf {Ω : Type u} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (s : WalkSteps d N) (b : ℝ) :
    mgf (fun z => ∑ k : ↥(Finset.Icc (1 : ℕ) N),
      X ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
        walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2) z) P b =
      mgf id ν b ^ N := by
  let j (k : ↥(Finset.Icc (1 : ℕ) N)) : ℕ+ × LatticeSite d :=
    ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
      walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)
  have hj : Function.Injective j := by
    intro k l h
    apply Subtype.ext
    exact congrArg (fun v : ℕ+ × LatticeSite d => v.1.val) h
  let Y (k : ↥(Finset.Icc (1 : ℕ) N)) := X (j k)
  have h := (hi.precomp hj).mgf_sum₀ (fun k => (hLaw (j k)).aemeasurable_fst)
    Finset.univ (t := b)
  change mgf (∑ k, Y k) P b = ∏ k, mgf (Y k) P b at h
  have hsum : (∑ k, Y k) = (fun z => ∑ k, Y k z) := by
    funext z
    exact Finset.sum_apply z Finset.univ Y
  rw [hsum] at h
  change mgf (fun z => ∑ k, Y k z) P b = _
  rw [h]
  calc
    (∏ k : ↥(Finset.Icc (1 : ℕ) N), mgf (X (j k)) P b) =
        ∏ _ : ↥(Finset.Icc (1 : ℕ) N), mgf id ν b :=
      Finset.prod_congr rfl (fun k _ => mgf_congr_of_identDistrib _ _ (hLaw (j k)) b)
    _ = mgf id ν b ^ N := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Nat.card_Icc, Nat.add_sub_cancel]

theorem integral_polymerPathWeight {Ω : Type u} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (s : WalkSteps d N) (β : ℝ≥0) :
    (∫ z, polymerPathWeight hd β (fun j => X j z) s ∂P) = mgf id ν β.val ^ N :=
  path_mgf hd ν P X hi hLaw s β.val

theorem integrable_polymerPathWeight {Ω : Type u} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (s : WalkSteps d N) (β : ℝ≥0) (hβ : β.val ∈ integrableExpSet id ν) :
    Integrable (fun z => polymerPathWeight hd β (fun j => X j z) s) P := by
  have hp := (path_mgf hd ν P X hi hLaw s β.val).symm ▸
    (pow_pos (mgf_pos hβ) N)
  exact mgf_pos_iff.mp hp

theorem integrable_partitionFunction {Ω : Type u} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (N : ℕ) (β : ℝ≥0) (hβ : β.val ∈ integrableExpSet id ν) :
    Integrable (fun z => partitionFunction hd β (fun j => X j z) N) P :=
  (integrable_finsetSum _ (fun s _ =>
    integrable_polymerPathWeight hd ν P X hi hLaw s β hβ)).div_const _

theorem integral_partitionFunction {Ω : Type u} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (N : ℕ) (β : ℝ≥0) (hβ : β.val ∈ integrableExpSet id ν) :
    (∫ z, partitionFunction hd β (fun j => X j z) N ∂P) = mgf id ν β.val ^ N := by
  let : NeZero d := ⟨hd.ne'⟩
  change (∫ z, (∑ s : WalkSteps d N,
    polymerPathWeight hd β (fun j => X j z) s) / (2 * (d : ℝ)) ^ N ∂P) = _
  rw [integral_div, integral_finsetSum _
    (fun s _ => integrable_polymerPathWeight hd ν P X hi hLaw s β hβ)]
  calc
    (∑ s : WalkSteps d N, ∫ z, polymerPathWeight hd β (fun j => X j z) s ∂P) /
        (2 * (d : ℝ)) ^ N =
      (∑ _ : WalkSteps d N, mgf id ν β.val ^ N) / (2 * (d : ℝ)) ^ N := by
        congr 1
        exact Finset.sum_congr rfl (fun s _ => integral_polymerPathWeight hd ν P X hi hLaw s β)
    _ = mgf id ν β.val ^ N := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_walkSteps]
      exact mul_div_cancel_left₀ _
        (pow_ne_zero _ (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hd.ne')))

theorem mean_log_le_log_mean {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    (∑ i, Real.log (f i)) / (Fintype.card ι : ℝ) ≤
      Real.log ((∑ i, f i) / (Fintype.card ι : ℝ)) := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : (∑ _ : ι, (Fintype.card ι : ℝ)⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hc.ne'
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (p := f) (fun _ _ => inv_nonneg.mpr hc.le) hw (fun i _ => hf i)
  simpa only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] using hj

theorem sum_polymerPathWeight_pos {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) : 0 < ∑ s : WalkSteps d N, polymerPathWeight hd β η s := by
  let : NeZero d := ⟨hd.ne'⟩
  exact Finset.sum_pos (fun s _ => polymerPathWeight_pos hd β η s) Finset.univ_nonempty

theorem polymerPathProbability_pos {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) :
    0 < polymerPathProbability hd β η N s :=
  div_pos (polymerPathWeight_pos hd β η s) (sum_polymerPathWeight_pos hd β η)

theorem sum_polymerPathProbability {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    (∑ s : WalkSteps d N, polymerPathProbability hd β η N s) = 1 := by
  unfold polymerPathProbability
  rw [← Finset.sum_div]
  exact div_self (sum_polymerPathWeight_pos hd β η).ne'

theorem polymerPathProbability_le_one {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) :
    polymerPathProbability hd β η N s ≤ 1 := by
  apply (div_le_one (sum_polymerPathWeight_pos hd β η)).2
  exact Finset.single_le_sum (fun t _ => (polymerPathWeight_pos hd β η t).le)
    (Finset.mem_univ s)

theorem measurable_polymerPathProbability {Ω : Type u} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    {X : (ℕ+ × LatticeSite d) → Ω → ℝ} (hm : ∀ j, Measurable (X j))
    (s : WalkSteps d N) :
    Measurable (fun z => polymerPathProbability hd β (fun j => X j z) N s) :=
  (measurable_polymerPathWeight hd β hm s).div
    (Finset.measurable_sum _ (fun t _ => measurable_polymerPathWeight hd β hm t))

theorem integrable_polymerPathProbability {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    {X : (ℕ+ × LatticeSite d) → Ω → ℝ} (hm : ∀ j, Measurable (X j))
    (s : WalkSteps d N) :
    Integrable (fun z => polymerPathProbability hd β (fun j => X j z) N s) P := by
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_polymerPathProbability hd β hm s).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_pos (polymerPathProbability_pos hd β _ s)]
    exact polymerPathProbability_le_one hd β _ s

theorem polymerPathWeight_congr_before {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    {η ζ : ℕ+ × LatticeSite d → ℝ}
    (h : ∀ j, j.1.val ≤ N → η j = ζ j) (s : WalkSteps d N) :
    polymerPathWeight hd β η s = polymerPathWeight hd β ζ s := by
  apply congrArg (fun a : ℝ => Real.exp ((β : ℝ) * a))
  apply Finset.sum_congr rfl
  intro k _
  exact h _ (Finset.mem_Icc.mp k.property).2

theorem partitionFunction_congr_before {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    {η ζ : ℕ+ × LatticeSite d → ℝ} (N : ℕ)
    (h : ∀ j, j.1.val ≤ N → η j = ζ j) :
    partitionFunction hd β η N = partitionFunction hd β ζ N := by
  apply congrArg (fun a : ℝ => a / (2 * (d : ℝ)) ^ N)
  exact Finset.sum_congr rfl (fun s _ => polymerPathWeight_congr_before hd β h s)

theorem polymerPathProbability_congr_before {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    {η ζ : ℕ+ × LatticeSite d → ℝ}
    (h : ∀ j, j.1.val ≤ N → η j = ζ j) (s : WalkSteps d N) :
    polymerPathProbability hd β η N s = polymerPathProbability hd β ζ N s :=
  congrArg₂ (· / ·) (polymerPathWeight_congr_before hd β h s)
    (Finset.sum_congr rfl (fun t _ => polymerPathWeight_congr_before hd β h t))

end
end LeanPractice.PathOverlap.Internal
