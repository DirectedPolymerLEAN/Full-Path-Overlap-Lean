module

public import LeanPractice.PathOverlap.Internal.ScalingDiscrete.Fibers
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The meeting event contains disjoint rectangles, one for each of times 1 through N.
Their masses dominate the full-horizon overlap, with the same factor 1/N. -/

open MeasureTheory Set
open scoped ENNReal NNReal Classical
namespace LeanPractice.PathOverlap.Internal.ScalingDiscrete
open ScalingWeak

public section

theorem overlap_le_meet {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
    (N : ℕ+) (a : {r : ℝ // 0 < r}) :
    ENNReal.ofReal (expectedIntervalOverlap (N := N.val) hd β ω
      1 N.val le_rfl N.property le_rfl) ≤
      meetMass (rescaledPolymerPathLaw hd β ω N.val a) (grid N) := by
  let Q : Measure (Paths d) := rescaledPolymerPathLaw hd β ω N.val a
  let μ := (grid N : Measure ℝ).prod (Q.prod Q)
  let K := Finset.Icc 1 N.val
  let time (k : ↥K) : ℝ := (k.val : ℝ) / N.val
  let t (k : ↥K) := projIcc 0 1 zero_le_one (time k)
  let A (k : ↥K) := {p : Paths d × Paths d | p.1 (t k) = p.2 (t k)}
  let E (k : ↥K) := {time k} ×ˢ A k
  have hm (k) : MeasurableSet (E k) := by
    have h : IsClosed (A k) := isClosed_eq
      (continuous_fst.eval continuous_const) (continuous_snd.eval continuous_const)
    exact (measurableSet_singleton _).prod h.measurableSet
  have hdj : (↑(Finset.univ : Finset ↥K) : Set ↥K).PairwiseDisjoint E := by
    intro i _ j _ hne
    refine disjoint_left.2 ?_
    rintro p ⟨hi, _⟩ ⟨hj, _⟩
    have he : time i = time j := Eq.trans (Eq.symm hi) hj
    apply hne
    apply Subtype.ext
    exact_mod_cast (div_left_inj' (size_pos N).ne').mp he
  unfold expectedIntervalOverlap
  refine le_trans (b := μ (⋃ k ∈ Finset.univ, E k)) ?_ (measure_mono ?_)
  · rw [measure_biUnion_finset hdj (fun k _ => hm k),
      Nat.card_Icc, Nat.add_sub_cancel, div_eq_mul_inv, mul_comm, ← one_div,
      Finset.mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg
      (one_div_nonneg.2 (size_pos N).le) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    apply Finset.sum_le_sum
    intro k _
    have hk := Finset.mem_Icc.mp k.property
    dsimp only [μ, E]
    rw [Measure.prod_prod, ENNReal.ofReal_mul (one_div_nonneg.2 (size_pos N).le)]
    exact mul_le_mul' (mass_grid N k.val hk) (sum_meet hd β ω N a k.val hk)
  · rintro ⟨r, p⟩ hp
    obtain ⟨k, h⟩ := mem_iUnion.mp hp
    obtain ⟨_, hr, ha⟩ := mem_iUnion.mp h
    change r = time k at hr
    subst r
    exact ha

end

end LeanPractice.PathOverlap.Internal.ScalingDiscrete
