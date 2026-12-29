module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp

/-! A finite difference-quotient limit implies the corresponding value limit. -/

open Set Filter
open scoped Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem tendsto_value_of_quotient {α : Type*} {L : Filter α} (x : α → ℝ)
    (f : α → ℝ) (a b s : ℝ) (hx : Tendsto x L (𝓝 a))
    (hne : ∀ᶠ t in L, x t ≠ a)
    (hq : Tendsto (fun t => (f t - b) / (x t - a)) L (𝓝 s)) :
    Tendsto f L (𝓝 b) := by
  have h := (hq.mul (hx.sub_const a)).add_const b
  simp only [sub_self, mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [hne] with t ht
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ht), sub_add_cancel]

end
end LeanPractice.PathOverlap.Internal
