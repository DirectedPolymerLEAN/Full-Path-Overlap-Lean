module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseVisitedBlockSites
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarsePairCoefficient
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseWalkPairSum

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal

/-- Under confinement, summing over the visited sites is summing over the
local arrivals, with the block offset added to each time. -/
private theorem sum_over_visits {d : ℕ} (n k : ℕ+) (a : LatticeSite d) (r : ℕ)
    (S : ↥(Finset.Icc (1 : ℕ+) n) → LatticeSite d)
    (hS : ∀ i : ↥(Finset.Icc (1 : ℕ+) n), ∀ j : Fin d, |S i j - a j| ≤ (r : ℤ))
    (f : ℕ+ × LatticeSite d → ℝ) :
    (∑ p ∈ coarseVisitedBlockSites n k a r S, f p.val) =
      ∑ i : ↥(Finset.Icc (1 : ℕ+) n),
        f (⟨(k.val - 1) * n.val + i.val.val, Nat.add_pos_right _ i.val.property⟩, S i) := by
  let m := (k.val - 1) * n.val
  have hlast : m + n.val = k.val * n.val := by
    unfold m
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ k.val from k.property)]
  let visit (i : ↥(Finset.Icc (1 : ℕ+) n)) : ↥(coarseSpaceTimeBlock n k a r) :=
    ⟨(⟨m + i.val.val, Nat.add_pos_right _ i.val.property⟩, S i), by
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · exact Nat.add_le_add_left i.val.property m
      · exact (Nat.add_le_add_left (show i.val.val ≤ n.val from
          (Finset.mem_Icc.mp i.property).2) m).trans_eq hlast
      · intro j
        have h := (abs_le.mp (hS i j)).1
        change a j - (r : ℤ) ≤ S i j
        omega
      · intro j
        have h := (abs_le.mp (hS i j)).2
        change S i j ≤ a j + (r : ℤ)
        omega⟩
  symm
  refine Finset.sum_bij (fun i _ => visit i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl, rfl⟩
  · intro i _ j _ hij
    have ht : m + i.val.val = m + j.val.val :=
      congrArg (fun p : ↥(coarseSpaceTimeBlock n k a r) => p.val.1.val) hij
    exact Subtype.ext (Subtype.ext (Nat.add_left_cancel ht))
  · intro p hp
    obtain ⟨i, ht, hx⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨i, Finset.mem_univ _, Subtype.ext (Prod.ext (Subtype.ext ht.symm) hx.symm)⟩

public section

theorem coarse_visited_pair_sum : (
∀ (d : ℕ) (n k : ℕ+) (a : LatticeSite d) (r : ℕ)
    (S : ↥(Finset.Icc (1 : ℕ+) n) → LatticeSite d),
  let B := coarseSpaceTimeBlock n k a r
  let T := coarseVisitedBlockSites n k a r S
  Set.InjOn (fun p : ↥B => p.val.1) (T : Set ↥B) ∧
    ∀ (hn : 1 < n.val) (C₆ C₇ : ℝ) (h₆ : 0 < C₆) (h₇ : 0 < C₇),
      (∀ i : ↥(Finset.Icc (1 : ℕ+) n), ∀ j : Fin d, |S i j - a j| ≤ (r : ℤ)) →
      let V := fun p q : ↥B => coarsePairCoefficient n hn C₆ C₇ h₆ h₇ p.val q.val
      (∑ p ∈ T, ∑ q ∈ T, V p q) = coarseWalkPairSum n hn C₇ h₇.le S / (100 * C₆ * C₇)
) := by
  intro d n k a r S B T
  constructor
  · intro p hp q hq he
    obtain ⟨i, hti, hxi⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨j, htj, hxj⟩ := (Finset.mem_filter.mp hq).2
    have hij : i = j := Subtype.ext (Subtype.ext (Nat.add_left_cancel
      (hti.symm.trans ((congrArg (fun t : ℕ+ => t.val) he).trans htj))))
    exact Subtype.ext (Prod.ext he (hxi.trans ((congrArg S hij).trans hxj.symm)))
  intro hn C₆ C₇ h₆ h₇ hS V
  let F := coarsePairCoefficient (d := d) n hn C₆ C₇ h₆ h₇
  let t : ↥(Finset.Icc (1 : ℕ+) n) → ℕ+ := fun i =>
    (⟨(k.val - 1) * n.val + i.val.val, Nat.add_pos_right _ i.val.property⟩ : ℕ+)
  change (∑ p ∈ T, ∑ q ∈ T, F p.val q.val) = _
  rw [sum_over_visits n k a r S hS (fun p => ∑ q ∈ T, F p q.val)]
  unfold coarseWalkPairSum
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_over_visits n k a r S hS (F (t i, S i)), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht : t i = t j ↔ i = j := by
    refine ⟨fun h => ?_, congrArg t⟩
    exact Subtype.ext (Subtype.ext (Nat.add_left_cancel
      (congrArg (fun u : ℕ+ => u.val) h)))
  have hlag : Nat.dist (t i).val (t j).val = Nat.dist i.val.val j.val.val :=
    Nat.dist_add_add_left _ _ _
  change F (t i, S i) (t j, S j) = _
  dsimp only [F, coarsePairCoefficient]
  simp only [ht, hlag]
  split_ifs <;> simp only [zero_mul, div_eq_mul_inv,
    mul_inv_rev, one_mul]
  ac_rfl

end
end LeanPractice.PathOverlap.Internal
