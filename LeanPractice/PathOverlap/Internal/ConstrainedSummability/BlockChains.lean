module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.HomogeneousChains
import Mathlib.Data.PNat.Interval
import Mathlib.Tactic

/-! The terminal-containing sets of positive block labels are exactly the
finite homogeneous renewal chains. No empty chain is counted at positive time. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
open RenewalComparison
public section

theorem terminal_block_gap_sum_eq_chain_sum (q : ℕ → ℝ) (m : ℕ+) :
    (∑ I ∈ (Finset.Icc (1 : ℕ+) m).powerset.filter (fun I => m ∈ I),
      ∏ j ∈ I, q (j.val - (I.filter (fun i => i < j)).sup (fun i => i.val))) =
      finiteConstrainedChainSum (fun i j => q (j - i)) m.val := by
  let e : ℕ+ ↪ ℕ := ⟨fun i => i.val, fun _ _ h => Subtype.ext h⟩
  have hmap : (Finset.Icc (1 : ℕ+) m).map e = Finset.Icc 1 m.val := by
    ext k
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
      have hh := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨show 1 ≤ j.val from hh.1, hh.2⟩
    · intro hk
      have hk' := Finset.mem_Icc.mp hk
      let j : ℕ+ := ⟨k, by omega⟩
      exact Finset.mem_map.mpr ⟨j, Finset.mem_Icc.mpr hk', rfl⟩
  have hweight (I : Finset ℕ+) :
      finiteChainWeight (fun i j => q (j - i)) 0 (I.map e) =
        ∏ j ∈ I, q (j.val - (I.filter (fun i => i < j)).sup (fun i => i.val)) := by
    unfold finiteChainWeight
    rw [Finset.prod_map]
    apply Finset.prod_congr rfl
    intro j _
    rw [Finset.filter_map, Finset.sup_map]
    simp only [Nat.zero_max]
    rfl
  rw [Finset.sum_filter]
  unfold finiteConstrainedChainSum
  calc
    _ = ∑ I ∈ (Finset.Icc (1 : ℕ+) m).powerset,
        if (I.map e).sup id = m.val then
          finiteChainWeight (fun i j => q (j - i)) 0 (I.map e) else 0 := by
      apply Finset.sum_congr rfl
      intro I hI
      have hsub : I.map e ⊆ Finset.Icc 1 m.val := by
        rw [← hmap]
        exact Finset.map_subset_map.mpr (Finset.mem_powerset.mp hI)
      have hmem : m.val ∈ I.map e ↔ m ∈ I := by
        change e m ∈ I.map e ↔ m ∈ I
        exact Finset.mem_map' e
      simp only [sup_eq_terminal_iff_mem m.pos hsub, hmem, hweight]
    _ = _ := by
      rw [← hmap]
      simp only [Finset.map_eq_image, Finset.powerset_image]
      rw [Finset.sum_image]
      intro I _ J _ hij
      exact Finset.image_injective e.injective hij

/-- A kernel of total mass below one makes the sum over all positive terminal
block labels finite. This does not assert an actual model bound by itself. -/
theorem terminal_block_gap_sums_summable (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n)
    (hq0 : q 0 = 0) (hqs : Summable q) (hqm : (∑' n, q n) < 1) :
    Summable (fun n : ℕ =>
      ∑ I ∈ (Finset.Icc (1 : ℕ+) ⟨n + 1, Nat.succ_pos n⟩).powerset.filter
          (fun I => (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) ∈ I),
        ∏ j ∈ I, q (j.val - (I.filter (fun i => i < j)).sup (fun i => i.val))) := by
  have hs := (summable_nat_add_iff 1).mpr (homogeneous_chain_sum_summable q hq hq0 hqs hqm)
  apply hs.congr
  intro n
  have ht := (terminal_block_gap_sum_eq_chain_sum q ⟨n + 1, Nat.succ_pos n⟩).symm
  simp only [PNat.mk_coe, Finset.sum_filter] at ht ⊢
  refine ht.trans ?_
  apply Finset.sum_congr rfl
  intro I _
  split_ifs <;> first | rfl | contradiction

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
