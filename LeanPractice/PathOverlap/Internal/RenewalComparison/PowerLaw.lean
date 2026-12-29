/-
The normalized-tail construction follows a proof developed for this project.
See `docs/SOURCES.md` for the argument and its mathematical source.
Mathlib is used by import; no upstream proof source is copied or modified.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# A normalized power-law tail dominating a bounded family of gap laws

For fixed `p > 1` and `B > 0`, normalize `n ^ (-p)` above a sufficiently large
cutoff. The resulting positive-gap probability law dominates the survival sums
of every probability law bounded by `B * n ^ (-p)`. Its scaled individual mass
is eventually exactly constant.
-/

open scoped BigOperators Classical ENNReal
open Filter

namespace LeanPractice.PathOverlap.Internal.RenewalComparison
public section

private theorem summable_survival (f : ℕ+ → ℝ) (hf : Summable f) (m : ℕ+) :
    Summable (fun n : ℕ+ => if m ≤ n then f n else 0) := by
  exact (hf.indicator (Set.Ici m)).congr
    (fun n => by simp only [Set.indicator_apply, Set.mem_Ici])

private theorem survival_pos (f : ℕ+ → ℝ) (hf : Summable f)
    (hpos : ∀ n, 0 < f n) (m : ℕ+) :
    0 < ∑' n : ℕ+, if m ≤ n then f n else 0 := by
  have h0 (n : ℕ+) : 0 ≤ if m ≤ n then f n else 0 := by
    split_ifs
    · exact (hpos n).le
    · exact le_rfl
  exact (summable_survival f hf m).tsum_pos h0 m
    (by simpa only [le_refl, ite_true] using hpos m)

private theorem tendsto_survival_zero (f : ℕ+ → ℝ) (hf : Summable f)
    (h0 : ∀ n, 0 ≤ f n) :
    Tendsto (fun m : ℕ+ => ∑' n : ℕ+, if m ≤ n then f n else 0)
      atTop (nhds 0) := by
  have hpoint (n : ℕ+) :
      Tendsto (fun m : ℕ+ => if m ≤ n then f n else 0) atTop (nhds 0) := by
    have heq : (fun _ : ℕ+ => (0 : ℝ)) =ᶠ[atTop]
        (fun m : ℕ+ => if m ≤ n then f n else 0) := by
      filter_upwards [eventually_ge_atTop (Nat.succPNat (n : ℕ))] with m hm
      have hnm : ¬ m ≤ n := by
        change ¬ (m : ℕ) ≤ (n : ℕ)
        change (n : ℕ) + 1 ≤ (m : ℕ) at hm
        exact not_le.mpr (Nat.lt_of_succ_le hm)
      simp only [hnm, ite_false]
    exact Tendsto.congr' heq tendsto_const_nhds
  have hbound : ∀ᶠ m : ℕ+ in atTop,
      ∀ n : ℕ+, ‖if m ≤ n then f n else 0‖ ≤ f n := by
    apply Eventually.of_forall
    intro m n
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (h0 n)]
    · simpa only [norm_zero] using h0 n
  simpa only [tsum_zero] using
    tendsto_tsum_of_dominated_convergence hf hpoint hbound

/-- A common dominating gap law whose scaled mass is eventually exactly constant.
The witnesses are chosen before the dominated probability law varies. -/
theorem exists_power_law_pmf_survival_eventually
    (p B : ℝ) (hp : 1 < p) (hB : 0 < B) :
    ∃ (K : PMF ℕ+) (b : ℝ), 0 < b ∧
      (∀ᶠ n : ℕ+ in atTop, (K n).toReal * Real.rpow (n : ℝ) p = b) ∧
      ∀ (R : ℕ+ → ℝ),
        (∀ r, 0 ≤ R r) →
        HasSum R 1 →
        (∀ r, R r ≤ B * Real.rpow (r : ℝ) (-p)) →
        ∀ m : ℕ+,
          (∑' r : ℕ+, if m ≤ r then R r else 0) ≤
            ∑' r : ℕ+, if m ≤ r then (K r).toReal else 0 := by
  let f : ℕ+ → ℝ := fun n => Real.rpow (n : ℝ) (-p)
  have hfN : Summable (fun n : ℕ => Real.rpow (n : ℝ) (-p)) :=
    Real.summable_nat_rpow.mpr (neg_lt_neg hp)
  have hf : Summable f := hfN.comp_injective PNat.coe_injective
  have hfpos (n : ℕ+) : 0 < f n :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.pos) (-p)
  obtain ⟨M, hM⟩ :=
    ((tendsto_survival_zero f hf (fun n => (hfpos n).le)).eventually
      (gt_mem_nhds (one_div_pos.mpr hB))).exists
  let g : ℕ+ → ℝ := fun n => if M ≤ n then f n else 0
  let T : ℝ := ∑' n : ℕ+, g n
  have hg : Summable g := summable_survival f hf M
  have hg0 (n : ℕ+) : 0 ≤ g n := by
    dsimp only [g]
    split_ifs
    · exact (hfpos n).le
    · exact le_rfl
  have hT : 0 < T := survival_pos f hf hfpos M
  have hBb : B ≤ 1 / T := by
    apply (le_div_iff₀ hT).2
    calc
      B * T ≤ B * (1 / B) := mul_le_mul_of_nonneg_left hM.le hB.le
      _ = 1 := by rw [one_div, mul_inv_cancel₀ hB.ne']
  have hsumENN : (∑' n : ℕ+, ENNReal.ofReal (g n)) = ENNReal.ofReal T :=
    (ENNReal.ofReal_tsum_of_nonneg hg0 hg).symm
  have hnorm0 : (∑' n : ℕ+, ENNReal.ofReal (g n)) ≠ 0 := by
    rw [hsumENN]
    exact (ENNReal.ofReal_pos.mpr hT).ne'
  let K : PMF ℕ+ := PMF.normalize (fun n => ENNReal.ofReal (g n))
    hnorm0 hg.tsum_ofReal_ne_top
  have hKreal (n : ℕ+) : (K n).toReal = g n / T := by
    dsimp only [K]
    rw [PMF.normalize_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      hsumENN, ENNReal.toReal_ofReal (hg0 n), ENNReal.toReal_ofReal hT.le]
    rfl
  have hKs : Summable (fun n : ℕ+ => (K n).toReal) :=
    ENNReal.summable_toReal K.tsum_coe_ne_top
  have hKsum : (∑' n : ℕ+, (K n).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun n => K.apply_ne_top n), K.tsum_coe,
      ENNReal.toReal_one]
  refine ⟨K, 1 / T, one_div_pos.mpr hT, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop M] with n hn
    rw [hKreal, show g n = f n by simp only [g, hn, ite_true]]
    change (Real.rpow (n : ℝ) (-p) / T) * Real.rpow (n : ℝ) p = 1 / T
    have hprod : Real.rpow (n : ℝ) (-p) * Real.rpow (n : ℝ) p = 1 := by
      calc
        _ = Real.rpow (n : ℝ) (-p + p) :=
          (Real.rpow_add (Nat.cast_pos.mpr n.pos) (-p) p).symm
        _ = 1 := by rw [neg_add_cancel]; exact Real.rpow_zero _
    rw [div_mul_eq_mul_div, hprod]
  · intro R hR0 hRsum hRB m
    have hRt := summable_survival R hRsum.summable m
    have hKt := summable_survival (fun n : ℕ+ => (K n).toReal) hKs m
    by_cases hMm : M ≤ m
    · apply hRt.tsum_le_tsum _ hKt
      intro r
      split_ifs with hmr
      · calc
          R r ≤ B * f r := hRB r
          _ ≤ f r / T := by
            simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
              mul_le_mul_of_nonneg_right hBb (hfpos r).le
          _ = (K r).toReal := by
            rw [hKreal]
            simp only [g, le_trans hMm hmr, ite_true]
      · exact le_rfl
    · have hmM : m < M := lt_of_not_ge hMm
      have hsurvivalK : (∑' r : ℕ+, if m ≤ r then (K r).toReal else 0) = 1 := by
        calc
          _ = ∑' r : ℕ+, (K r).toReal := by
            apply tsum_congr
            intro r
            by_cases hmr : m ≤ r
            · exact ite_eq_left hmr
            · have hMr : ¬ M ≤ r := fun h => hmr (le_trans hmM.le h)
              rw [ite_eq_right hmr, hKreal,
                show g r = 0 by simp only [g, hMr, ite_false], zero_div]
          _ = 1 := hKsum
      rw [hsurvivalK]
      calc
        _ ≤ ∑' r : ℕ+, R r := by
          apply hRt.tsum_le_tsum _ hRsum.summable
          intro r
          split_ifs
          · exact le_rfl
          · exact hR0 r
        _ = 1 := hRsum.tsum_eq

/-- A power-law probability mass function uniformly dominates every probability
law with the given pointwise power-law bound. -/
theorem exists_power_law_pmf_survival
    (p B : ℝ) (hp : 1 < p) (hB : 0 < B) :
    ∃ (K : PMF ℕ+) (b : ℝ), 0 < b ∧
      Tendsto
        (fun n : ℕ+ => (K n).toReal * Real.rpow (n : ℝ) p)
        atTop (nhds b) ∧
      ∀ (R : ℕ+ → ℝ),
        (∀ r, 0 ≤ R r) →
        HasSum R 1 →
        (∀ r, R r ≤ B * Real.rpow (r : ℝ) (-p)) →
        ∀ m : ℕ+,
          (∑' r : ℕ+, if m ≤ r then R r else 0) ≤
            ∑' r : ℕ+, if m ≤ r then (K r).toReal else 0 := by
  obtain ⟨K, b, hb, hmass, hsurvival⟩ :=
    exists_power_law_pmf_survival_eventually p B hp hB
  refine ⟨K, b, hb, ?_, hsurvival⟩
  exact Tendsto.congr' (EventuallyEq.symm hmass) tendsto_const_nhds

end
end LeanPractice.PathOverlap.Internal.RenewalComparison
