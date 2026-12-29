module

public import Drafts.PathOverlap.Providers.WalkPinningConditionalVarianceBound
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
open LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal
public section

/-- The exact negative quadratic mean on a selected simple-walk interval. -/
theorem tilted_expectation_one_interval_quadratic_mean {d r : ℕ}
    (hd : 0 < d) (hr : 0 < r) (M : Fin r → Fin r → ℝ) (hMd : ∀ i, M i i = 0) :
    let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
    let E := walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A
      (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)
    E (fun s => -(∑ p : Fin r × Fin r, M p.1 p.2 * realStepDot (s p.1) (s p.2))) =
      (∑ p : Fin r × Fin r, M p.1 p.2) / (((r + r : ℕ) : ℝ) - 1) := by
  dsimp only
  let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
  let hA : ∀ k ∈ A, (0 : Fin (r + 1)).val < k.val :=
    fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1
  let E := walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A hA
  let Q (s : WalkSteps d r) : ℝ := ∑ p : Fin r × Fin r, M p.1 p.2 * realStepDot (s p.1) (s p.2)
  have hmean : E Q = (∑ p : Fin r × Fin r, M p.1 p.2) * (-1 / (((r + r : ℕ) : ℝ) - 1)) := by
    change walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A hA
      (fun s => ∑ p : Fin r × Fin r, M p.1 p.2 * realStepDot (s p.1) (s p.2)) = _
    rw [tilted_expectation_sum]
    simp_rw [tilted_expectation_const_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.1 = p.2
    · rw [hp, hMd, zero_mul, zero_mul]
    · rw [tilted_expectation_one_interval_step_dot hd hr p.1 p.2 hp]
  have hneg : E (fun s => -Q s) = -E Q := by
    simpa only [neg_one_mul] using tilted_expectation_const_mul hd (0 : Fin (r + 1)) A hA (-1) Q
  change E (fun s => -Q s) = _
  rw [hneg, hmean]
  ring

/-- An upper bound on physical separation gives the corresponding lower matrix coefficient. -/
theorem change_matrix_entry_lower_of_distance_le (L : ℕ+) (r : ℕ) (_hr : 0 < r)
    (i j : ↥(Finset.Icc (1 : ℕ) L.val)) (hij : i ≠ j)
    (hdist : |(j.val : ℝ) - (i.val : ℝ)| ≤ (r : ℝ)) :
    (Real.sqrt ((L.val : ℝ) * Real.log (L.val : ℝ)))⁻¹ * (Real.sqrt (r : ℝ))⁻¹ ≤
      walkPinningChangeMatrixEntry L i j := by
  have hdiff : (j.val : ℝ) - (i.val : ℝ) ≠ 0 := by
    intro he
    apply hij
    apply Subtype.ext
    exact_mod_cast (sub_eq_zero.mp he).symm
  have hroot : 0 < Real.sqrt |(j.val : ℝ) - (i.val : ℝ)| := Real.sqrt_pos.mpr (abs_pos.mpr hdiff)
  have hle := one_div_le_one_div_of_le hroot (Real.sqrt_le_sqrt hdist)
  rw [walkPinningChangeMatrixEntry_of_ne L hij]
  have hinv : (Real.sqrt (r : ℝ))⁻¹ ≤ (Real.sqrt |(j.val : ℝ) - (i.val : ℝ)|)⁻¹ := by
    simpa only [one_div] using hle
  exact mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- The number of ordered distinct pairs gives a lower bound for a zero-diagonal matrix sum. -/
theorem finite_zero_diagonal_matrix_sum_lower {r : ℕ} (M : Fin r → Fin r → ℝ)
    (hMd : ∀ i, M i i = 0) (c : ℝ) (hc : ∀ i j, i ≠ j → c ≤ M i j) :
    (r : ℝ) * ((r : ℝ) - 1) * c ≤ ∑ p : Fin r × Fin r, M p.1 p.2 := by
  have hsum : (∑ p : Fin r × Fin r, if p.1 = p.2 then (0 : ℝ) else c) =
      (r : ℝ) * ((r : ℝ) - 1) * c := by
    have he (i j : Fin r) : (if i = j then (0 : ℝ) else c) = c - if i = j then c else 0 := by
      split_ifs <;> ring
    simp_rw [Fintype.sum_prod_type, he, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← hsum]
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : p.1 = p.2
  · rw [ite_eq_left hp, hp, hMd]
  · rw [ite_eq_right hp]
    exact hc p.1 p.2 hp

/-- The scalar square-root reward in the exact interval mean. -/
theorem interval_mean_scalar_lower (r : ℕ) (hr : 0 < r) :
    (Real.sqrt (r : ℝ) - 1) / 2 ≤
      ((r : ℝ) * ((r : ℝ) - 1) * (Real.sqrt (r : ℝ))⁻¹) / (((r + r : ℕ) : ℝ) - 1) := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
  have hu : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr0
  have hu1 : 1 ≤ Real.sqrt (r : ℝ) := by
    have h := Real.sqrt_le_sqrt hrR
    simpa only [Real.sqrt_one] using h
  have hs := Real.sq_sqrt hr0.le
  have hcancel : (r : ℝ) * (Real.sqrt (r : ℝ))⁻¹ = Real.sqrt (r : ℝ) := by
    rw [← div_eq_mul_inv]
    apply (div_eq_iff hu.ne').mpr
    nlinarith only [hs]
  have hn : (r : ℝ) * ((r : ℝ) - 1) * (Real.sqrt (r : ℝ))⁻¹ =
      Real.sqrt (r : ℝ) * ((r : ℝ) - 1) := by
    calc
      _ = ((r : ℝ) * (Real.sqrt (r : ℝ))⁻¹) * ((r : ℝ) - 1) := by ring
      _ = _ := by rw [hcancel]
  rw [hn]
  have hd : 0 < (((r + r : ℕ) : ℝ) - 1) := by push_cast; linarith
  apply (le_div_iff₀ hd).mpr
  have hpos := mul_nonneg (sub_nonneg.mpr hu1) (by positivity : 0 ≤ 2 * Real.sqrt (r : ℝ) + 1)
  push_cast
  nlinarith [hpos]

/-- A coefficient lower bound produces the square-root reward for an actual selected interval. -/
theorem tilted_expectation_one_interval_quadratic_mean_lower {d r : ℕ}
    (hd : 0 < d) (hr : 0 < r) (M : Fin r → Fin r → ℝ) (hMd : ∀ i, M i i = 0)
    (c : ℝ) (hc : 0 ≤ c) (hM : ∀ i j, i ≠ j → c * (Real.sqrt (r : ℝ))⁻¹ ≤ M i j) :
    let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
    let E := walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A
      (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)
    c * (Real.sqrt (r : ℝ) - 1) / 2 ≤
      E (fun s => -(∑ p : Fin r × Fin r, M p.1 p.2 * realStepDot (s p.1) (s p.2))) := by
  dsimp only
  rw [tilted_expectation_one_interval_quadratic_mean hd hr M hMd]
  have hsum := finite_zero_diagonal_matrix_sum_lower M hMd (c * (Real.sqrt (r : ℝ))⁻¹) hM
  have hdR : 0 < (((r + r : ℕ) : ℝ) - 1) := by
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    push_cast
    linarith
  calc
    _ = c * ((Real.sqrt (r : ℝ) - 1) / 2) := by ring
    _ ≤ c * (((r : ℝ) * ((r : ℝ) - 1) * (Real.sqrt (r : ℝ))⁻¹) /
        (((r + r : ℕ) : ℝ) - 1)) := mul_le_mul_of_nonneg_left (interval_mean_scalar_lower r hr) hc
    _ = ((r : ℝ) * ((r : ℝ) - 1) * (c * (Real.sqrt (r : ℝ))⁻¹)) /
        (((r + r : ℕ) : ℝ) - 1) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hsum hdR.le

/-- The actual block coefficients on a physical interval supply that coefficient lower bound. -/
theorem tilted_expectation_physical_interval_quadratic_mean_lower {d r : ℕ}
    (hd : 0 < d) (hr : 0 < r) (L : ℕ+) (a : ℕ) (ha : a + r ≤ L.val) :
    let e : Fin r → ↥(Finset.Icc (1 : ℕ) L.val) :=
      fun i => ⟨a + i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
    let E := walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A
      (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)
    (Real.sqrt ((L.val : ℝ) * Real.log (L.val : ℝ)))⁻¹ * (Real.sqrt (r : ℝ) - 1) / 2 ≤
      E (fun s => -(∑ p : Fin r × Fin r,
        walkPinningChangeMatrixEntry L (e p.1) (e p.2) * realStepDot (s p.1) (s p.2))) := by
  dsimp only
  let e : Fin r → ↥(Finset.Icc (1 : ℕ) L.val) :=
    fun i => ⟨a + i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  apply tilted_expectation_one_interval_quadratic_mean_lower hd hr
    (fun i j => walkPinningChangeMatrixEntry L (e i) (e j))
    (fun i => walkPinningChangeMatrixEntry_diag L (e i)) _ (by positivity)
  intro i j hij
  have he : e i ≠ e j := by
    intro h
    apply hij
    apply Fin.ext
    have hh := congrArg (fun k : ↥(Finset.Icc (1 : ℕ) L.val) => k.val) h
    change a + i.val + 1 = a + j.val + 1 at hh
    omega
  apply change_matrix_entry_lower_of_distance_le L r hr (e i) (e j) he
  change |((a + j.val + 1 : ℕ) : ℝ) - ((a + i.val + 1 : ℕ) : ℝ)| ≤ (r : ℝ)
  have hi : (i.val : ℝ) < (r : ℝ) := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < (r : ℝ) := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  push_cast
  apply abs_le.mpr
  constructor <;> linarith


end
end LeanPractice.PathOverlap.Internal.ConditionalMean
