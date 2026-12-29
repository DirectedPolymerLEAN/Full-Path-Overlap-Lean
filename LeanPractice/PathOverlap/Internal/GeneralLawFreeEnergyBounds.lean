module

public import LeanPractice.PathOverlap.Internal.FiniteFreeEnergyBounds
public import LeanPractice.PathOverlap.Internal.PositiveSuperadditiveLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Jensen lower bounds and a shifted Fekete lemma for laws with arbitrary mean. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem integral_log_polymerPathWeight_eq_mean {Ω : Type*} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hX : ∀ j, Integrable (X j) P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (s : WalkSteps d N) :
    (∫ z, Real.log (polymerPathWeight hd β (fun j => X j z) s) ∂P) =
      (N : ℝ) * (β : ℝ) * (∫ x, x ∂ν) := by
  let j (k : ↥(Finset.Icc (1 : ℕ) N)) : ℕ+ × LatticeSite d :=
    ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
      walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)
  have hfun : (fun z => Real.log (polymerPathWeight hd β (fun j => X j z) s)) =
      (fun z => (β : ℝ) * ∑ k, X (j k) z) := by
    funext z
    exact Real.log_exp _
  rw [hfun, integral_const_mul, integral_finsetSum _ (fun k _ => hX (j k))]
  have he (k : ↥(Finset.Icc (1 : ℕ) N)) :
      (∫ z, X (j k) z ∂P) = ∫ x, x ∂ν := (hLaw (j k)).integral_eq
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

theorem expected_log_partition_ge_mean {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hX : ∀ j, Integrable (X j) P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (N : ℕ) (hlog : Integrable (fun z => Real.log (partitionFunction hd β (fun j => X j z) N)) P) :
    (N : ℝ) * (β : ℝ) * (∫ x, x ∂ν) ≤
      ∫ z, Real.log (partitionFunction hd β (fun j => X j z) N) ∂P := by
  let : NeZero d := ⟨hd.ne'⟩
  let A (z : Ω) := (∑ s : WalkSteps d N,
    Real.log (polymerPathWeight hd β (fun j => X j z) s)) / (Fintype.card (WalkSteps d N) : ℝ)
  have hAi : Integrable A P :=
    (integrable_finsetSum _ (fun s _ => integrable_log_polymerPathWeight hd β hX s)).div_const _
  have hA : (∫ z, A z ∂P) = (N : ℝ) * (β : ℝ) * (∫ x, x ∂ν) := by
    rw [show A = _ from rfl, integral_div,
      integral_finsetSum _ (fun s _ => integrable_log_polymerPathWeight hd β hX s)]
    simp only [integral_log_polymerPathWeight_eq_mean hd β ν P X hX hLaw,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (WalkSteps d N) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  calc
    _ = ∫ z, A z ∂P := hA.symm
    _ ≤ _ := integral_mono hAi hlog (fun z => by
      have h := mean_log_le_log_mean (fun s : WalkSteps d N =>
        polymerPathWeight_pos hd β (fun j => X j z) s)
      simpa only [A, partitionFunction, card_walkSteps] using h)

theorem exists_limit_of_superadditive_pnat_lower_bound
    (a : ℕ+ → ℝ) (lower upper : ℝ)
    (ha : ∀ n, lower ≤ a n) (hb : ∀ n, a n ≤ upper)
    (hs : ∀ m n, (m.val : ℝ) * a m + (n.val : ℝ) * a n ≤
      ((m + n).val : ℝ) * a (m + n)) :
    ∃ f : ℝ, Tendsto a atTop (𝓝 f) ∧ (∀ n, a n ≤ f) ∧ lower ≤ f ∧ f ≤ upper := by
  let b (n : ℕ+) := a n - lower
  have hbs : ∀ m n, (m.val : ℝ) * b m + (n.val : ℝ) * b n ≤
      ((m + n).val : ℝ) * b (m + n) := by
    intro m n
    have h := hs m n
    change (m.val : ℝ) * a m + (n.val : ℝ) * a n ≤
      ((m.val + n.val : ℕ) : ℝ) * a (m + n) at h
    rw [Nat.cast_add] at h
    change (m.val : ℝ) * (a m - lower) + (n.val : ℝ) * (a n - lower) ≤
      ((m.val + n.val : ℕ) : ℝ) * (a (m + n) - lower)
    rw [Nat.cast_add]
    nlinarith only [h]
  obtain ⟨g, hg, hbg, hg0, hgu⟩ := exists_limit_of_superadditive_pnat b (upper - lower)
    (fun n => sub_nonneg.mpr (ha n)) (fun n => sub_le_sub_right (hb n) lower) hbs
  refine ⟨g + lower, ?_, ?_, ?_, ?_⟩
  · simpa only [b, sub_add_cancel] using hg.add_const lower
  · intro n
    have h := hbg n
    dsimp only [b] at h
    linarith only [h]
  · linarith only [hg0]
  · linarith only [hgu]

end
end LeanPractice.PathOverlap.Internal
