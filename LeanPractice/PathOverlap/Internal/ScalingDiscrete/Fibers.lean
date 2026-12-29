module

public import LeanPractice.PathOverlap.Internal.ScalingDiscrete.Grid
public import LeanPractice.PathOverlap.Frozen.Revised.RescaledPolymerPathLaw
public import LeanPractice.PathOverlap.Internal.FinitePolymerOverlap

/-! At a grid time the interpolated path is the rescaled walk. Distinct lattice
sites give disjoint sets of paths even when several walks end at the same site. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal Classical
namespace LeanPractice.PathOverlap.Internal.ScalingDiscrete
open ScalingWeak

noncomputable section
public section

variable {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
  (N : ℕ+) (a : {r : ℝ // 0 < r})

lemma at_grid (s : WalkSteps d N.val) (k : ℕ) (hk : k ≤ N.val) :
    rescaledWalkPath hd a s (projIcc 0 1 zero_le_one ((k : ℝ) / N.val)) =
      fun i => (walkPositionAt hd s k hk i : ℝ) / a.val := by
  have hm : (k : ℝ) / N.val ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) (size_pos N).le,
      (div_le_one (size_pos N)).2 (by exact_mod_cast hk)⟩
  rw [projIcc_of_mem _ hm]
  funext i
  let K : Fin (N.val + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have he : (N.val : ℝ) * ((k : ℝ) / N.val) = k := mul_div_cancel₀ _ (size_pos N).ne'
  simp only [rescaledWalkPath, ContinuousMap.coe_mk, he]
  rw [Finset.sum_eq_single K]
  · simp [K]
  · intro j _ hj
    have hne : k ≠ j.val := fun e => hj (Fin.ext e.symm)
    have hb : 1 ≤ |(k : ℝ) - (j.val : ℝ)| := by
      rcases lt_or_gt_of_ne hne with h | h
      · have hr : (k : ℝ) + 1 ≤ j.val := by exact_mod_cast h
        exact le_trans (by linarith : (1 : ℝ) ≤ -((k : ℝ) - j.val)) (neg_le_abs _)
      · have hr : (j.val : ℝ) + 1 ≤ k := by exact_mod_cast h
        exact le_trans (by linarith : (1 : ℝ) ≤ (k : ℝ) - j.val) (le_abs_self _)
    rw [max_eq_left (sub_nonpos.2 hb), zero_mul, zero_div]
  · simp

lemma scale_inj {x y : LatticeSite d} (e : (fun i => (x i : ℝ) / a.val) =
    fun i => (y i : ℝ) / a.val) : x = y := by
  funext i
  have h := (div_left_inj' a.property.ne').mp (congrFun e i)
  exact_mod_cast h

lemma visit_le (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N.val) (x : LatticeSite d) :
    ENNReal.ofReal (polymerVisitProbability hd β ω k hk x) ≤
      (rescaledPolymerPathLaw hd β ω N.val a : Measure (Paths d))
        {γ | γ (projIcc 0 1 zero_le_one ((k : ℝ) / N.val)) =
          fun i => (x i : ℝ) / a.val} := by
  change _ ≤ (∑ s : WalkSteps d N.val,
    ENNReal.ofReal (polymerPathProbability hd β ω N.val s) •
      Measure.dirac (rescaledWalkPath hd a s) : Measure (Paths d)) _
  rw [polymerVisitProbability, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => by
    split <;> first | exact (polymerPathProbability_pos hd β ω s).le | exact le_rfl)]
  apply Finset.sum_le_sum
  intro s _
  split
  · rename_i hs
    rw [Measure.dirac_apply_of_mem (by
      change rescaledWalkPath hd a s _ = _
      rw [at_grid hd N a s k hk.2, hs]), mul_one]
  · rw [ENNReal.ofReal_zero]
    exact bot_le

lemma sum_meet (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N.val) :
    let t := projIcc 0 1 zero_le_one ((k : ℝ) / N.val)
    let Q : Measure (Paths d) := rescaledPolymerPathLaw hd β ω N.val a
    ENNReal.ofReal (∑ x ∈ Finset.univ.image (fun s : WalkSteps d N.val =>
        walkPositionAt hd s k hk.2), polymerVisitProbability hd β ω k hk x ^ 2) ≤
      (Q.prod Q) {p | p.1 t = p.2 t} := by
  intro t Q
  let A (x : LatticeSite d) : Set (Paths d) := {γ | γ t = fun i => (x i : ℝ) / a.val}
  let S := Finset.univ.image (fun s : WalkSteps d N.val => walkPositionAt hd s k hk.2)
  have hm (x) : MeasurableSet (A x) :=
    (show IsClosed {γ : Paths d | γ t = fun i => (x i : ℝ) / a.val} from
      isClosed_eq (continuous_id.eval continuous_const) continuous_const).measurableSet
  have hdj : (S : Set (LatticeSite d)).PairwiseDisjoint (fun x => A x ×ˢ A x) := by
    intro x _ y _ hne
    refine disjoint_left.2 ?_
    rintro p ⟨hx, _⟩ ⟨hy, _⟩
    exact hne (scale_inj a (Eq.trans (Eq.symm hx) hy))
  refine le_trans (b := (Q.prod Q) (⋃ x ∈ S, A x ×ˢ A x)) ?_ (measure_mono ?_)
  · rw [measure_biUnion_finset hdj (fun x _ => (hm x).prod (hm x)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    apply Finset.sum_le_sum
    intro x _
    rw [Measure.prod_prod, ENNReal.ofReal_pow (polymerVisitProbability_nonneg hd β ω k hk x),
      sq]
    exact mul_le_mul' (visit_le hd β ω N a k hk x) (visit_le hd β ω N a k hk x)
  · intro p hp
    obtain ⟨x, h⟩ := mem_iUnion.mp hp
    obtain ⟨_, hx, hy⟩ := mem_iUnion.mp h
    exact Eq.trans hx (Eq.symm hy)

end
end

end LeanPractice.PathOverlap.Internal.ScalingDiscrete
