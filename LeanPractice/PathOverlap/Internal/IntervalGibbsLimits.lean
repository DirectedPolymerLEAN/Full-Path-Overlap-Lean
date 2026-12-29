module

public import LeanPractice.PathOverlap.Internal.IntervalGibbsBounds
import Mathlib.Order.Filter.AtTopBot.Field

/-! A uniform estimate for interval values passes to their finite suprema.
The ratio-limit premise below is a conditional support lemma input, supplied
by the exact independently certified frozen interval theorem in the final
path-disorder proof. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem interval_sSup_limit_of_card_bound (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1)
    (t : ℝ) (ht : 0 < t) (K : ℝ) (hK : 0 ≤ K)
    (u err : ∀ N : ℕ+, ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ N.val → ℝ)
    (hu : ∀ N a b ha hab hb, 0 ≤ u N a b ha hab hb)
    (hbound : ∀ N a b ha hab hb, u N a b ha hab hb ≤ err N a b ha hab hb / t +
      K / (t * ((Finset.Icc a b).card : ℝ)))
    (hlim : Tendsto (fun N : ℕ+ => sSup {q : ℝ |
      ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
        η * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧ q = err N a b ha hab hb})
      atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun N : ℕ+ => sSup {q : ℝ |
      ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
        η * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧ q = u N a b ha hab hb})
      atTop (𝓝 (0 : ℝ)) := by
  let R (N : ℕ+) := sSup {q : ℝ |
    ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ) ∧ q = err N a b ha hab hb}
  let B (N : ℕ+) := R N / t + K / ((t * η) * (N.val : ℝ))
  have hcast : Tendsto (fun N : ℕ+ => (N.val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hdenom : Tendsto (fun N : ℕ+ => (t * η) * (N.val : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (mul_pos ht hη.1) hcast
  have hKl : Tendsto (fun N : ℕ+ => K / ((t * η) * (N.val : ℝ))) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hdenom
  have hBl : Tendsto B atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_div, add_zero] using (hlim.div_const t).add hKl
  apply squeeze_zero (fun N => interval_sSup_nonneg N η hη.2 (u N) (hu N)) (fun N => ?_) hBl
  apply interval_sSup_le N η hη.2 (u N) (B N)
  intro a b ha hab hb hmacro
  have hR : err N a b ha hab hb ≤ R N :=
    (interval_value_family_properties N η hη.2 (err N)).2.2 a b ha hab hb hmacro
  have hpos : 0 < (t * η) * (N.val : ℝ) :=
    mul_pos (mul_pos ht hη.1) (Nat.cast_pos.mpr N.property)
  have hden : (t * η) * (N.val : ℝ) ≤ t * ((Finset.Icc a b).card : ℝ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmacro ht.le
  exact (hbound N a b ha hab hb).trans
    (add_le_add (div_le_div_of_nonneg_right hR ht.le) (div_le_div_of_nonneg_left hK hpos hden))

end
end LeanPractice.PathOverlap.Internal
