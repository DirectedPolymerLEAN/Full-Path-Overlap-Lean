module

public import LeanPractice.PathOverlap.Internal.PartitionPerturbation
public import LeanPractice.PathOverlap.Internal.ProductConcentration
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith

/-! Finite disorder layers and bounded clipping, used only inside concentration proofs. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal

@[expose] public section

def clampDisorder (T : ℝ≥0) (x : ℝ) : ℝ := max (-(T : ℝ)) (min (T : ℝ) x)

theorem abs_clampDisorder_le (T : ℝ≥0) (x : ℝ) : |clampDisorder T x| ≤ (T : ℝ) := by
  apply abs_le.mpr
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith only [T.coe_nonneg]) (min_le_left _ _)

theorem clampDisorder_eq (T : ℝ≥0) {x : ℝ} (hx : |x| ≤ (T : ℝ)) :
    clampDisorder T x = x := by
  exact (congrArg (max (-(T : ℝ))) (min_eq_right (abs_le.mp hx).2)).trans
    (max_eq_right (abs_le.mp hx).1)

theorem measurable_clampDisorder (T : ℝ≥0) : Measurable (clampDisorder T) :=
  measurable_const.max (measurable_const.min measurable_id)

theorem abs_clampDisorder_sub_le (T : ℝ≥0) (x y : ℝ) :
    |clampDisorder T x - clampDisorder T y| ≤ 2 * (T : ℝ) := by
  calc
    _ ≤ |clampDisorder T x| + |clampDisorder T y| := abs_sub _ _
    _ ≤ (T : ℝ) + T := add_le_add (abs_clampDisorder_le T x) (abs_clampDisorder_le T y)
    _ = _ := by ring

/-- A finite list of physical-time layers. Future coordinates are irrelevant to
the fixed horizon and are filled with zero only for this auxiliary representation. -/
def rowEnvironment {d N : ℕ} (U : Fin N → LatticeSite d → ℝ)
    (j : ℕ+ × LatticeSite d) : ℝ :=
  if h : j.1.val ≤ N then
    U ⟨j.1.val - 1, lt_of_lt_of_le (Nat.sub_lt j.1.property Nat.zero_lt_one) h⟩ j.2 else 0

theorem rowEnvironment_at {d N : ℕ} (U : Fin N → LatticeSite d → ℝ)
    (i : Fin N) (x : LatticeSite d) :
    rowEnvironment U ((⟨i.val + 1, Nat.zero_lt_succ _⟩ : ℕ+), x) = U i x := by
  unfold rowEnvironment
  split
  · congr 2
  · rename_i h
    exact False.elim (h (Nat.succ_le_iff.mpr i.isLt))

theorem rowEnvironment_update_off {d N : ℕ} (U : Fin N → LatticeSite d → ℝ)
    (i : Fin N) (v : LatticeSite d → ℝ) (j : ℕ+ × LatticeSite d)
    (hj : j.1 ≠ (⟨i.val + 1, Nat.zero_lt_succ _⟩ : ℕ+)) :
    rowEnvironment (Function.update U i v) j = rowEnvironment U j := by
  unfold rowEnvironment
  split
  · rename_i h
    apply congrArg (fun f : LatticeSite d → ℝ => f j.2)
    apply Function.update_of_ne
    intro heq
    apply hj
    apply Subtype.ext
    have hv := congrArg (fun k : Fin N => k.val) heq
    exact (Nat.sub_add_cancel j.1.property).symm.trans (congrArg (· + 1) hv)
  · rfl

theorem measurable_rowEnvironment {d N : ℕ} (j : ℕ+ × LatticeSite d) :
    Measurable (fun U : Fin N → LatticeSite d → ℝ => rowEnvironment U j) := by
  unfold rowEnvironment
  split
  · exact (measurable_pi_apply j.2).comp (measurable_pi_apply _)
  · exact measurable_const

theorem hasSubgaussianMGF_clipped_rows {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (μ : Measure (LatticeSite d → ℝ)) [IsProbabilityMeasure μ] (T : ℝ≥0) :
    let F : (Fin N → LatticeSite d → ℝ) → ℝ := fun U =>
      Real.log (partitionFunction hd β (fun j => clampDisorder T (rowEnvironment U j)) N)
    HasSubgaussianMGF (fun U => F U - ∫ V, F V ∂Measure.pi (fun _ : Fin N => μ))
      ((N : ℝ≥0) * (2 * β * T) ^ 2) (Measure.pi (fun _ : Fin N => μ)) := by
  intro F
  have hm : Measurable F :=
    (measurable_partitionFunction hd β
      (fun j => (measurable_clampDisorder T).comp (measurable_rowEnvironment j)) N).log
  have hb (U : Fin N → LatticeSite d → ℝ) : |F U| ≤ (β : ℝ) * (N : ℝ) * T :=
    abs_log_partitionFunction_le_of_bounded hd β _ T fun _ => abs_clampDisorder_le T _
  apply hasSubgaussianMGF_pi_of_bounded_differences μ (2 * β * T) N F hm hb
  intro i U v
  have h := abs_log_partitionFunction_sub_le_of_one_time hd β
    (fun j => clampDisorder T (rowEnvironment (Function.update U i v) j))
    (fun j => clampDisorder T (rowEnvironment U j))
    (⟨i.val + 1, Nat.zero_lt_succ _⟩ : ℕ+) (Nat.succ_le_iff.mpr i.isLt) (2 * T)
    (fun j hj => congrArg (clampDisorder T) (rowEnvironment_update_off U i v j hj))
    (fun x => abs_clampDisorder_sub_le T _ _)
  change |F (Function.update U i v) - F U| ≤ _ at h
  convert h using 1
  push_cast
  ring

end
end LeanPractice.PathOverlap.Internal
