module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.PreviousMarkedTime
public import LeanPractice.PathOverlap.Frozen.WalkPinning.MarkedWeight
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalConstrainedPartitionFunction
public import LeanPractice.PathOverlap.Frozen.WalkPinning.VisitedBlocks
public import LeanPractice.PathOverlap.Frozen.WalkPinning.CoarsePartitionFunction
public import LeanPractice.PathOverlap.WalkPinningRenewal
public import LeanPractice.PathOverlap.WalkPinningMomentSummability
public import Mathlib.Data.PNat.Interval
import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal
public section

/-- The previous marked time is strictly earlier than the queried positive time. -/
theorem walkPinningPreviousMarkedTime_lt {N : ℕ}
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (k : ↥(Finset.Icc (1 : ℕ) N)) :
    (walkPinningPreviousMarkedTime A k).val < k.val := by
  change (A.filter (fun j => j.val < k.val)).sup (fun j => j.val) < k.val
  apply (Finset.sup_lt_iff (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)).2
  intro j hj
  exact (Finset.mem_filter.mp hj).2

@[simp] theorem walkPinningPreviousMarkedTime_empty {N : ℕ}
    (k : ↥(Finset.Icc (1 : ℕ) N)) : (walkPinningPreviousMarkedTime ∅ k).val = 0 := by
  simp only [walkPinningPreviousMarkedTime, Finset.filter_empty, Finset.sup_empty, bot_eq_zero]

/-- A new mark at or after a query does not change its strictly earlier predecessor. -/
theorem walkPinningPreviousMarkedTime_insert_of_le {N : ℕ}
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (k j : ↥(Finset.Icc (1 : ℕ) N))
    (hjk : j.val ≤ k.val) :
    walkPinningPreviousMarkedTime (insert k A) j = walkPinningPreviousMarkedTime A j := by
  apply Fin.ext
  simp only [walkPinningPreviousMarkedTime, Finset.filter_insert, not_lt.mpr hjk, ite_false]

/-- At a new largest mark the predecessor is the maximum of the earlier selected times. -/
theorem walkPinningPreviousMarkedTime_insert_largest {N : ℕ}
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (k : ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ j ∈ A, j.val < k.val) :
    (walkPinningPreviousMarkedTime (insert k A) k).val = A.sup (fun j => j.val) := by
  change ((insert k A).filter (fun j => j.val < k.val)).sup (fun j => j.val) = _
  rw [Finset.filter_insert]
  simp only [lt_self_iff_false, ite_false]
  rw [Finset.filter_eq_self.mpr hA]

@[simp] theorem walkPinningMarkedWeight_empty {d N : ℕ} (hd : 0 < d)
    (hd3 : 3 ≤ d) (z : ℝ) (s : WalkSteps d N) : walkPinningMarkedWeight hd hd3 z s ∅ = 1 := by
  simp only [walkPinningMarkedWeight, Finset.prod_empty]

/-- Inserting the largest selected time adds exactly its final transition factor. -/
theorem walkPinningMarkedWeight_insert_largest {d N : ℕ} (hd : 0 < d)
    (hd3 : 3 ≤ d) (z : ℝ) (s : WalkSteps d N)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (k : ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ j ∈ A, j.val < k.val) :
    walkPinningMarkedWeight hd hd3 z s (insert k A) =
      ((z / (walkCollisionGreenFunction hd).toReal) *
        simpleWalkTransitionProbability hd
          (k.val - (walkPinningPreviousMarkedTime A k).val)
          (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
            walkPositionAt hd s (walkPinningPreviousMarkedTime A k).val
              (Nat.le_of_lt_succ (walkPinningPreviousMarkedTime A k).isLt))) *
        walkPinningMarkedWeight hd hd3 z s A := by
  have hk : k ∉ A := fun hk => (lt_irrefl k.val) (hA k hk)
  let F (j : ↥(Finset.Icc (1 : ℕ) N)) (i : Fin (N + 1)) : ℝ :=
    (z / (walkCollisionGreenFunction hd).toReal) *
      simpleWalkTransitionProbability hd (j.val - i.val)
        (walkPositionAt hd s j.val (Finset.mem_Icc.mp j.property).2 -
          walkPositionAt hd s i.val (Nat.le_of_lt_succ i.isLt))
  change (∏ j ∈ insert k A, F j (walkPinningPreviousMarkedTime (insert k A) j)) =
    F k (walkPinningPreviousMarkedTime A k) * ∏ j ∈ A, F j (walkPinningPreviousMarkedTime A j)
  rw [Finset.prod_insert hk]
  apply congrArg₂ (fun x y : ℝ => x * y)
  · exact congrArg (F k) (walkPinningPreviousMarkedTime_insert_of_le A k k le_rfl)
  · apply Finset.prod_congr rfl
    intro j hj
    exact congrArg (F j) (walkPinningPreviousMarkedTime_insert_of_le A k j (hA j hj).le)


/-- Nonnegative renewal parameters give nonnegative finite summands. -/
theorem walkPinningMarkedWeight_nonneg {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    {z : ℝ} (hz : 0 ≤ z) (s : WalkSteps d N) (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    0 ≤ walkPinningMarkedWeight hd hd3 z s A := by
  unfold walkPinningMarkedWeight
  apply Finset.prod_nonneg
  intro k _
  exact mul_nonneg (div_nonneg hz ENNReal.toReal_nonneg)
    (simpleWalkTransitionProbability_nonneg hd _ _)

@[simp] theorem walkPinningVisitedBlocks_empty {N : ℕ} (L : ℕ+) :
    walkPinningVisitedBlocks (N := N) L ∅ = ∅ := by
  rfl

@[simp] theorem walkPinningVisitedBlocks_insert {N : ℕ} (L : ℕ+)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (k : ↥(Finset.Icc (1 : ℕ) N)) :
    walkPinningVisitedBlocks L (insert k A) =
      insert (⟨(k.val - 1) / (L : ℕ) + 1, Nat.succ_pos _⟩ : ℕ+)
        (walkPinningVisitedBlocks L A) := by
  unfold walkPinningVisitedBlocks
  exact Finset.image_insert _ _ _

theorem walkPinningVisitedBlocks_mono {N : ℕ} (L : ℕ+)
    {A B : Finset ↥(Finset.Icc (1 : ℕ) N)} (hAB : A ⊆ B) :
    walkPinningVisitedBlocks L A ⊆ walkPinningVisitedBlocks L B := Finset.image_subset_image hAB

/-- The endpoint-max condition really requires selecting the terminal time when N>0. -/
theorem sup_marked_times_eq_iff_terminal_mem {N : ℕ} (hN : 0 < N)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    A.sup (fun k => k.val) = N ↔
      (⟨N, Finset.mem_Icc.mpr ⟨hN, le_rfl⟩⟩ : ↥(Finset.Icc (1 : ℕ) N)) ∈ A := by
  constructor
  · intro hsup
    have hne : A.Nonempty := by
      by_contra hn
      have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      simp only [he, Finset.sup_empty, bot_eq_zero] at hsup
      omega
    obtain ⟨k, hk, he⟩ := Finset.sup_mem_of_nonempty (f := fun k => k.val) hne
    have hkN : k.val = N := he.trans hsup
    have hk' : k = (⟨N, Finset.mem_Icc.mpr ⟨hN, le_rfl⟩⟩ : ↥(Finset.Icc (1 : ℕ) N)) := Subtype.ext hkN
    exact hk' ▸ hk
  · intro hmem
    exact le_antisymm (Finset.sup_le (fun k _ => (Finset.mem_Icc.mp k.property).2)) (Finset.le_sup (f := fun k => k.val) hmem)

/-- Every selected time contributes its actual one-based physical block. -/
theorem walkPinningVisitedBlocks_mem {N : ℕ} (L : ℕ+)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (k : ↥(Finset.Icc (1 : ℕ) N)) (hk : k ∈ A) :
    (⟨(k.val - 1) / (L : ℕ) + 1, Nat.succ_pos _⟩ : ℕ+) ∈ walkPinningVisitedBlocks L A :=
  Finset.mem_image_of_mem _ hk

/-- At a positive horizon, a nonzero block contribution must include the terminal block. -/
theorem walkPinningCoarsePartitionFunction_eq_zero_of_terminal_block_not_mem {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (hN : 0 < N) (z : ℝ) (L : ℕ+)
    (s : WalkSteps d N) (I : Finset ℕ+)
    (hI : (⟨(N - 1) / (L : ℕ) + 1, Nat.succ_pos _⟩ : ℕ+) ∉ I) :
    walkPinningCoarsePartitionFunction hd hd3 z L s I = 0 := by
  unfold walkPinningCoarsePartitionFunction
  apply Finset.sum_eq_zero
  intro A _
  by_cases h : A.sup (fun k => k.val) = N ∧ walkPinningVisitedBlocks L A = I
  · have hk := (sup_marked_times_eq_iff_terminal_mem hN A).mp h.1
    have hm := walkPinningVisitedBlocks_mem L A _ hk
    rw [h.2] at hm
    exact False.elim (hI hm)
  · exact ite_eq_right h

/-- Grouping by the exact visited-block set is an exact finite decomposition. -/
theorem walkPinningRenewalConstrainedPartitionFunction_eq_sum_coarse {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (z : ℝ) (L : ℕ+) (s : WalkSteps d N) :
    walkPinningRenewalConstrainedPartitionFunction hd hd3 z s =
      ∑ I ∈ (Finset.univ : Finset (Finset ↥(Finset.Icc (1 : ℕ) N))).image
        (walkPinningVisitedBlocks L), walkPinningCoarsePartitionFunction hd hd3 z L s I := by
  unfold walkPinningRenewalConstrainedPartitionFunction walkPinningCoarsePartitionFunction
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : A.sup (fun k => k.val) = N
  · simp only [hA, true_and]
    have hi : walkPinningVisitedBlocks L A ∈
        (Finset.univ : Finset (Finset ↥(Finset.Icc (1 : ℕ) N))).image (walkPinningVisitedBlocks L) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ A)
    rw [Finset.sum_ite_eq]
    exact (ite_eq_left hi).symm
  · simp only [hA, false_and, ite_false, Finset.sum_const_zero]

/-- A weighted prefix and a later prescribed site, with arbitrary unused final increments. -/
theorem average_walk_two_times {d M K N : ℕ} (hd : 0 < d)
    (hMK : M ≤ K) (hKN : K ≤ N) (F : WalkSteps d M → ℝ) (x y : LatticeSite d) :
    ((∑ u : WalkSteps d N,
      if walkPositionAt hd u M (hMK.trans hKN) = x ∧ walkPositionAt hd u K hKN = y
        then F (fun j => u (Fin.castLE (hMK.trans hKN) j)) else 0) /
      (2 * (d : ℝ)) ^ N) =
    ((∑ a : WalkSteps d M, if walkPositionAt hd a M le_rfl = x then F a else 0) /
      (2 * (d : ℝ)) ^ M) * simpleWalkTransitionProbability hd (K - M) (y - x) := by
  let H (v : WalkSteps d K) : ℝ :=
    if walkPositionAt hd v M hMK = x ∧ walkPositionAt hd v K le_rfl = y
      then F (fun j => v (Fin.castLE hMK j)) else 0
  have hu (u : WalkSteps d N) :
      (if walkPositionAt hd u M (hMK.trans hKN) = x ∧ walkPositionAt hd u K hKN = y
        then F (fun j => u (Fin.castLE (hMK.trans hKN) j)) else 0) =
      H (fun j => u (Fin.castLE hKN j)) := by
    dsimp only [H]
    rw [walkPositionAt_prefix hd hKN u M hMK, walkPositionAt_prefix hd hKN u K le_rfl]
    congr 2
  calc
    _ = (∑ u : WalkSteps d N, H (fun j => u (Fin.castLE hKN j))) /
        (2 * (d : ℝ)) ^ N := congrArg (fun a : ℝ => a / (2 * (d : ℝ)) ^ N)
          (Finset.sum_congr rfl (fun u _ => hu u))
    _ = (∑ v : WalkSteps d K, H v) / (2 * (d : ℝ)) ^ K := average_walk_prefix_le hd hKN H
    _ = _ := average_walk_endpoint_extension_le hd hMK F x y

/-- Equality of physical times transports the bound proof without changing the position. -/
theorem walkPositionAt_congr_time {d N : ℕ} (hd : 0 < d) (s : WalkSteps d N)
    {k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) (hkl : k = l) :
    walkPositionAt hd s k hk = walkPositionAt hd s l hl := by
  cases hkl
  rfl

/-- Every walk starts at the origin, independently of its horizon. -/
theorem walkPositionAt_zero_time {d N : ℕ} (hd : 0 < d) (s : WalkSteps d N) :
    walkPositionAt hd s 0 (Nat.zero_le N) = 0 := by
  funext i
  simp only [walkPositionAt, Nat.not_lt_zero, false_and, ite_false,
    Finset.sum_const_zero, Pi.zero_apply]

/-- The product for one selected-time set is exactly its finite joint collision average.
Unselected collisions are unrestricted; the statement also holds for signed real z. -/
theorem walkPinningMarkedWeight_eq_collision_average {d N : ℕ} (hd : 0 < d)
    (hd3 : 3 ≤ d) (z : ℝ) (s : WalkSteps d N)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    walkPinningMarkedWeight hd hd3 z s A =
      (∑ u : WalkSteps d N, ∏ k ∈ A,
        if walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
            walkPositionAt hd u k.val (Finset.mem_Icc.mp k.property).2
          then z / (walkCollisionGreenFunction hd).toReal else 0) / (2 * (d : ℝ)) ^ N := by
  symm
  induction A using Finset.induction_on_max with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, card_walkSteps, walkPinningMarkedWeight_empty]
    exact div_self (pow_ne_zero _ (by positivity))
  | insert k A hmax ih =>
    have hmax' : ∀ j ∈ A, j.val < k.val := fun j hj => hmax j hj
    have hk : k ∉ A := fun hk => (lt_irrefl k.val) (hmax' k hk)
    let M := A.sup (fun j => j.val)
    have hMN : M ≤ N := Finset.sup_le (fun j _ => (Finset.mem_Icc.mp j.property).2)
    have hMk : M < k.val :=
      (Finset.sup_lt_iff (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)).2 hmax'
    have hkN : k.val ≤ N := (Finset.mem_Icc.mp k.property).2
    let q := z / (walkCollisionGreenFunction hd).toReal
    let x := walkPositionAt hd s M hMN
    let y := walkPositionAt hd s k.val hkN
    let F (v : WalkSteps d M) : ℝ := ∏ j : A,
      if walkPositionAt hd s j.val.val (Finset.mem_Icc.mp j.val.property).2 =
          walkPositionAt hd v j.val.val (Finset.le_sup (f := fun j => j.val) j.property)
        then q else 0
    have hw (u : WalkSteps d N) :
        (∏ j ∈ A, if walkPositionAt hd s j.val (Finset.mem_Icc.mp j.property).2 =
            walkPositionAt hd u j.val (Finset.mem_Icc.mp j.property).2 then q else 0) =
        F (fun j => u (Fin.castLE hMN j)) := by
      rw [← Finset.prod_coe_sort A]
      dsimp only [F]
      apply Finset.prod_congr rfl
      intro j _
      rw [walkPositionAt_prefix hd hMN u j.val.val (Finset.le_sup (f := fun j => j.val) j.property)]
    have hsupp (v : WalkSteps d M) :
        (if walkPositionAt hd v M le_rfl = x then F v else 0) = F v := by
      by_cases he : walkPositionAt hd v M le_rfl = x
      · exact ite_eq_left he
      · rw [ite_eq_right he]
        symm
        by_cases hne : A.Nonempty
        · obtain ⟨j, hj, hval⟩ := Finset.sup_mem_of_nonempty (f := fun j => j.val) hne
          have hjM : j.val = M := hval
          have hsj := walkPositionAt_congr_time hd s (Finset.mem_Icc.mp j.property).2 hMN hjM
          have hvj := walkPositionAt_congr_time hd v
            (Finset.le_sup (f := fun j => j.val) hj) le_rfl hjM
          have hneq : ¬ (walkPositionAt hd s j.val (Finset.mem_Icc.mp j.property).2 =
              walkPositionAt hd v j.val (Finset.le_sup (f := fun j => j.val) hj)) :=
            fun h => he (hvj.symm.trans (h.symm.trans hsj))
          exact Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : A)) (ite_eq_right hneq)
        · have hA : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have hM : M = 0 := by simp only [M, hA, Finset.sup_empty, bot_eq_zero]
          have hv := walkPositionAt_congr_time hd v le_rfl (Nat.zero_le M) hM
          have hs := walkPositionAt_congr_time hd s hMN (Nat.zero_le N) hM
          have he' : walkPositionAt hd v M le_rfl = x := by
            dsimp only [x]
            rw [hv, hs]
            exact (walkPositionAt_zero_time hd v).trans (walkPositionAt_zero_time hd s).symm
          exact False.elim (he he')
    have hmean : (∑ v : WalkSteps d M, F v) / (2 * (d : ℝ)) ^ M =
        walkPinningMarkedWeight hd hd3 z s A := by
      calc
        _ = (∑ u : WalkSteps d N, F (fun j => u (Fin.castLE hMN j))) /
            (2 * (d : ℝ)) ^ N := (average_walk_prefix_le hd hMN F).symm
        _ = (∑ u : WalkSteps d N, ∏ j ∈ A,
            if walkPositionAt hd s j.val (Finset.mem_Icc.mp j.property).2 =
                walkPositionAt hd u j.val (Finset.mem_Icc.mp j.property).2 then q else 0) /
            (2 * (d : ℝ)) ^ N := congrArg (fun a : ℝ => a / (2 * (d : ℝ)) ^ N)
              (Finset.sum_congr rfl (fun u _ => (hw u).symm))
        _ = _ := ih
    have hpoint (u : WalkSteps d N) :
        (∏ j ∈ insert k A,
          if walkPositionAt hd s j.val (Finset.mem_Icc.mp j.property).2 =
              walkPositionAt hd u j.val (Finset.mem_Icc.mp j.property).2 then q else 0) =
        q * (if walkPositionAt hd u M hMN = x ∧ walkPositionAt hd u k.val hkN = y
          then F (fun j => u (Fin.castLE hMN j)) else 0) := by
      rw [Finset.prod_insert hk, hw, ← hsupp]
      rw [walkPositionAt_prefix hd hMN u M le_rfl]
      have hkflag : (walkPositionAt hd s k.val hkN = walkPositionAt hd u k.val hkN) ↔
          (walkPositionAt hd u k.val hkN = y) := by dsimp only [y]; exact eq_comm
      simp only [hkflag]
      by_cases hm : walkPositionAt hd u M hMN = x <;>
        by_cases hk' : walkPositionAt hd u k.val hkN = y <;>
        simp only [hm, hk', and_self, and_true, and_false, ite_true, ite_false, mul_zero, zero_mul]
    have hp : (walkPinningPreviousMarkedTime A k).val = M := by
      change (A.filter (fun j => j.val < k.val)).sup (fun j => j.val) = _
      rw [Finset.filter_eq_self.mpr hmax']
    have hpos := walkPositionAt_congr_time hd s
      (Nat.le_of_lt_succ (walkPinningPreviousMarkedTime A k).isLt) hMN hp
    have hweight : walkPinningMarkedWeight hd hd3 z s (insert k A) =
        (q * simpleWalkTransitionProbability hd (k.val - M) (y - x)) *
          walkPinningMarkedWeight hd hd3 z s A := by
      rw [walkPinningMarkedWeight_insert_largest hd hd3 z s A k hmax', hpos, hp]
    calc
      _ = (∑ u : WalkSteps d N,
          q * (if walkPositionAt hd u M hMN = x ∧ walkPositionAt hd u k.val hkN = y
            then F (fun j => u (Fin.castLE hMN j)) else 0)) / (2 * (d : ℝ)) ^ N :=
        congrArg (fun a : ℝ => a / (2 * (d : ℝ)) ^ N)
          (Finset.sum_congr rfl (fun u _ => hpoint u))
      _ = q * (((∑ v : WalkSteps d M,
          if walkPositionAt hd v M le_rfl = x then F v else 0) / (2 * (d : ℝ)) ^ M) *
          simpleWalkTransitionProbability hd (k.val - M) (y - x)) := by
        rw [← Finset.mul_sum, mul_div_assoc, average_walk_two_times hd hMk.le hkN F x y]
      _ = q * (((∑ v : WalkSteps d M, F v) / (2 * (d : ℝ)) ^ M) *
          simpleWalkTransitionProbability hd (k.val - M) (y - x)) := by
        rw [Finset.sum_congr rfl (fun v _ => hsupp v)]
      _ = _ := by rw [hmean, hweight]; ring

/-- Expanding finite products, restricted to subsets containing a prescribed element. -/
theorem sum_products_subsets_containing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (f : ι → ℝ) :
    (∑ A : Finset ι, if a ∈ A then ∏ k ∈ A, f k else 0) =
      f a * ∏ k ∈ (Finset.univ : Finset ι).erase a, (1 + f k) := by
  have hpow : (Finset.univ : Finset (Finset ι)) = (Finset.univ : Finset ι).powerset := by
    ext A
    simp only [Finset.mem_univ, Finset.mem_powerset, Finset.subset_univ]
  have huniv : (Finset.univ : Finset ι) = insert a (Finset.univ.erase a) :=
    (Finset.insert_erase (Finset.mem_univ a)).symm
  change (∑ A ∈ (Finset.univ : Finset (Finset ι)),
    if a ∈ A then ∏ k ∈ A, f k else 0) = _
  rw [hpow]
  conv_lhs => rw [huniv]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase a Finset.univ)]
  have hn (A : Finset ι) (hA : A ∈ (Finset.univ.erase a).powerset) : a ∉ A :=
    fun ha => (Finset.notMem_erase a Finset.univ) ((Finset.mem_powerset.mp hA) ha)
  have hzero : (∑ A ∈ (Finset.univ.erase a).powerset,
      if a ∈ A then ∏ k ∈ A, f k else 0) = 0 :=
    Finset.sum_eq_zero (fun A hA => ite_eq_right (hn A hA))
  rw [hzero, zero_add]
  calc
    _ = ∑ A ∈ (Finset.univ.erase a).powerset, f a * ∏ k ∈ A, f k := by
      apply Finset.sum_congr rfl
      intro A hA
      rw [ite_eq_left (Finset.mem_insert_self a A), Finset.prod_insert (hn A hA)]
    _ = f a * ∑ A ∈ (Finset.univ.erase a).powerset, ∏ k ∈ A, f k := (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [← Finset.prod_one_add]

/-- At positive N, selecting the terminal collision gives the source's rescaling factor. -/
theorem sum_terminal_collision_products {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    (h : ℝ) (s u : WalkSteps d N) :
    (∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
      if A.sup (fun k => k.val) = N then ∏ k ∈ A,
        (if walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
            walkPositionAt hd u k.val (Finset.mem_Icc.mp k.property).2 then Real.exp h - 1 else 0)
      else 0) =
    if walkPositionAt hd s N le_rfl = walkPositionAt hd u N le_rfl then
      (1 - Real.exp (-h)) * Real.exp (h * (walkCollisionCount hd s u : ℝ)) else 0 := by
  let a : ↥(Finset.Icc (1 : ℕ) N) := ⟨N, Finset.mem_Icc.mpr ⟨hN, le_rfl⟩⟩
  let f (k : ↥(Finset.Icc (1 : ℕ) N)) : ℝ :=
    if walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
        walkPositionAt hd u k.val (Finset.mem_Icc.mp k.property).2 then Real.exp h - 1 else 0
  change (∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
    if A.sup (fun k => k.val) = N then ∏ k ∈ A, f k else 0) = _
  simp only [sup_marked_times_eq_iff_terminal_mem hN]
  rw [sum_products_subsets_containing a f]
  have hprod : (∏ k : ↥(Finset.Icc (1 : ℕ) N), (1 + f k)) =
      Real.exp (h * (walkCollisionCount hd s u : ℝ)) := by
    rw [exp_walkCollisionCount_eq_prod]
    apply Finset.prod_congr rfl
    intro k _
    dsimp only [f]
    split_ifs <;> ring
  by_cases he : walkPositionAt hd s N le_rfl = walkPositionAt hd u N le_rfl
  · have hfa : f a = Real.exp h - 1 := ite_eq_left he
    rw [ite_eq_left he, hfa]
    have hfull : Real.exp h * ∏ k ∈ (Finset.univ : Finset ↥(Finset.Icc (1 : ℕ) N)).erase a,
        (1 + f k) = Real.exp (h * (walkCollisionCount hd s u : ℝ)) := by
      calc
        _ = (1 + f a) * ∏ k ∈ (Finset.univ : Finset ↥(Finset.Icc (1 : ℕ) N)).erase a,
            (1 + f k) := by rw [hfa]; ring
        _ = ∏ k : ↥(Finset.Icc (1 : ℕ) N), (1 + f k) :=
          Finset.mul_prod_erase Finset.univ (fun k => 1 + f k) (Finset.mem_univ a)
        _ = _ := hprod
    have hkappa : (1 - Real.exp (-h)) * Real.exp h = Real.exp h - 1 := by
      rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [← hfull, ← mul_assoc, hkappa]
  · have hfa : f a = 0 := ite_eq_right he
    rw [hfa, zero_mul, ite_eq_right he]

/-- The literal renewal series is the rescaled original constrained function
at every strictly positive horizon, for every real collision reward. -/
theorem walkPinningRenewalConstrainedPartitionFunction_eq_original {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (hN : 0 < N) (h : ℝ) (s : WalkSteps d N) :
    walkPinningRenewalConstrainedPartitionFunction hd hd3
      ((Real.exp h - 1) * (walkCollisionGreenFunction hd).toReal) s =
      (1 - Real.exp (-h)) * walkPinningConstrainedPartitionFunction hd h s := by
  have hG := (walkCollisionGreenFunction_toReal_pos hd hd3).ne'
  have hq : ((Real.exp h - 1) * (walkCollisionGreenFunction hd).toReal) /
      (walkCollisionGreenFunction hd).toReal = Real.exp h - 1 := mul_div_cancel_right₀ _ hG
  have hterm (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
      (if A.sup (fun k => k.val) = N then walkPinningMarkedWeight hd hd3
        ((Real.exp h - 1) * (walkCollisionGreenFunction hd).toReal) s A else 0) =
      (∑ u : WalkSteps d N, if A.sup (fun k => k.val) = N then ∏ k ∈ A,
        (if walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
            walkPositionAt hd u k.val (Finset.mem_Icc.mp k.property).2 then Real.exp h - 1 else 0)
        else 0) / (2 * (d : ℝ)) ^ N := by
    by_cases hA : A.sup (fun k => k.val) = N
    · simp only [hA, ite_true]
      rw [walkPinningMarkedWeight_eq_collision_average, hq]
    · simp only [hA, ite_false, Finset.sum_const_zero, zero_div]
  unfold walkPinningRenewalConstrainedPartitionFunction
  rw [Finset.sum_congr rfl (fun A _ => hterm A), ← Finset.sum_div, Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun u _ => sum_terminal_collision_products hd hN h s u)]
  have hnum : (∑ u : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = walkPositionAt hd u N le_rfl then
        (1 - Real.exp (-h)) * Real.exp (h * (walkCollisionCount hd s u : ℝ)) else 0) =
      (1 - Real.exp (-h)) * ∑ u : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = walkPositionAt hd u N le_rfl then
          Real.exp (h * (walkCollisionCount hd s u : ℝ)) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    split_ifs <;> simp only [mul_zero]
  rw [hnum, mul_div_assoc, walkPinningConstrainedPartitionFunction]

@[simp] theorem walkPinningRenewalConstrainedPartitionFunction_zero {d : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (z : ℝ) (s : WalkSteps d 0) :
    walkPinningRenewalConstrainedPartitionFunction hd hd3 z s = 1 := by
  have : IsEmpty ↥(Finset.Icc (1 : ℕ) 0) := ⟨fun k => by
    have h := Finset.mem_Icc.mp k.property
    omega⟩
  have he : (default : Finset ↥(Finset.Icc (1 : ℕ) 0)) = ∅ := rfl
  simp [walkPinningRenewalConstrainedPartitionFunction, he]

@[simp] theorem walkPinningCoarsePartitionFunction_zero {d : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (z : ℝ) (L : ℕ+) (s : WalkSteps d 0) (I : Finset ℕ+) :
    walkPinningCoarsePartitionFunction hd hd3 z L s I = if I = ∅ then 1 else 0 := by
  have : IsEmpty ↥(Finset.Icc (1 : ℕ) 0) := ⟨fun k => by
    have h := Finset.mem_Icc.mp k.property
    omega⟩
  have he : (default : Finset ↥(Finset.Icc (1 : ℕ) 0)) = ∅ := rfl
  simp [walkPinningCoarsePartitionFunction, he, eq_comm]

theorem walkPinningRenewalConstrainedPartitionFunction_nonneg {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) {z : ℝ} (hz : 0 ≤ z) (s : WalkSteps d N) :
    0 ≤ walkPinningRenewalConstrainedPartitionFunction hd hd3 z s := by
  unfold walkPinningRenewalConstrainedPartitionFunction
  apply Finset.sum_nonneg
  intro A _
  split_ifs
  · exact walkPinningMarkedWeight_nonneg hd hd3 hz s A
  · exact le_rfl

theorem walkPinningCoarsePartitionFunction_nonneg {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) {z : ℝ} (hz : 0 ≤ z) (L : ℕ+)
    (s : WalkSteps d N) (I : Finset ℕ+) : 0 ≤ walkPinningCoarsePartitionFunction hd hd3 z L s I := by
  unfold walkPinningCoarsePartitionFunction
  apply Finset.sum_nonneg
  intro A _
  split_ifs
  · exact walkPinningMarkedWeight_nonneg hd hd3 hz s A
  · exact le_rfl

/-- Restricting to one visited-block pattern can only decrease a nonnegative sum. -/
theorem walkPinningCoarsePartitionFunction_le_renewal {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) {z : ℝ} (hz : 0 ≤ z) (L : ℕ+)
    (s : WalkSteps d N) (I : Finset ℕ+) :
    walkPinningCoarsePartitionFunction hd hd3 z L s I ≤
      walkPinningRenewalConstrainedPartitionFunction hd hd3 z s := by
  unfold walkPinningCoarsePartitionFunction walkPinningRenewalConstrainedPartitionFunction
  apply Finset.sum_le_sum
  intro A _
  by_cases ht : A.sup (fun k => k.val) = N
  · simp only [ht, true_and, ite_true]
    by_cases hi : walkPinningVisitedBlocks L A = I
    · simp only [hi, ite_true, le_refl]
    · simpa only [hi, ite_false] using walkPinningMarkedWeight_nonneg hd hd3 hz s A
  · simp only [ht, false_and, ite_false, le_refl]

/-- The exact decomposition supports the fractional-power bound for nonnegative parameters. -/
theorem walkPinningRenewalConstrainedPartitionFunction_rpow_le_sum_coarse {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) {z γ : ℝ} (hz : 0 ≤ z) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (L : ℕ+) (s : WalkSteps d N) :
    (walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) ^ γ ≤
      ∑ I ∈ (Finset.univ : Finset (Finset ↥(Finset.Icc (1 : ℕ) N))).image
        (walkPinningVisitedBlocks L), (walkPinningCoarsePartitionFunction hd hd3 z L s I) ^ γ := by
  rw [walkPinningRenewalConstrainedPartitionFunction_eq_sum_coarse hd hd3 z L s]
  exact rpow_finset_sum_le_sum_rpow _ _
    (fun I _ => walkPinningCoarsePartitionFunction_nonneg hd hd3 hz L s I) hγ hγ1

/-- The critical renewal parameter is exactly one, with the original positive-time normalization. -/
theorem walkPinningRenewalConstrainedPartitionFunction_one_eq_original {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (hN : 0 < N) (s : WalkSteps d N) :
    walkPinningRenewalConstrainedPartitionFunction hd hd3 1 s =
      (1 - Real.exp (-Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹))) *
        walkPinningConstrainedPartitionFunction hd
          (Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹)) s := by
  have h := walkPinningRenewalConstrainedPartitionFunction_eq_original hd hd3 hN
    (Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹)) s
  rw [walkPinning_critical_rescaled_parameter hd hd3] at h
  exact h

/-- The one-based block of a positive time ends at or after that time. -/
theorem physical_time_le_block_endpoint (L : ℕ+) {k : ℕ} (hk : 0 < k) :
    k ≤ ((k - 1) / (L : ℕ) + 1) * (L : ℕ) := by
  have hmod := Nat.mod_lt (k - 1) L.property
  have hdiv : (k - 1) / (L : ℕ) * (L : ℕ) + (k - 1) % (L : ℕ) = k - 1 := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  calc
    k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    _ = ((k - 1) / (L : ℕ) * (L : ℕ) + (k - 1) % (L : ℕ)) + 1 := by rw [hdiv]
    _ = (k - 1) / (L : ℕ) * (L : ℕ) + ((k - 1) % (L : ℕ) + 1) := Nat.add_assoc _ _ _
    _ ≤ (k - 1) / (L : ℕ) * (L : ℕ) + (L : ℕ) :=
      Nat.add_le_add_left (Nat.succ_le_of_lt hmod) _
    _ = _ := by rw [Nat.add_mul, one_mul]


/-- A time no later than mL has block label no larger than m. -/
theorem physical_block_index_le (L : ℕ+) {k m : ℕ} (hk : 0 < k)
    (hkm : k ≤ m * (L : ℕ)) : (k - 1) / (L : ℕ) + 1 ≤ m := by
  apply Nat.succ_le_of_lt
  apply (Nat.div_lt_iff_lt_mul L.property).2
  exact (Nat.sub_lt hk (by decide : 0 < 1)).trans_le hkm

/-- The positive endpoint mL belongs to the terminal block m. -/
theorem physical_terminal_block (m L : ℕ+) :
    (((m : ℕ) * (L : ℕ) - 1) / (L : ℕ) + 1) = (m : ℕ) := by
  have hk : 0 < (m : ℕ) * (L : ℕ) := Nat.mul_pos m.property L.property
  apply Nat.le_antisymm (physical_block_index_le L hk le_rfl)
  have hb := physical_time_le_block_endpoint L hk
  by_contra hn
  have hlt := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hn) L.property
  exact (not_le_of_gt hlt) hb

/-- Every visited label lies in the finite physical block interval. -/
theorem walkPinningVisitedBlocks_subset_blocks {N : ℕ} (m L : ℕ+)
    (hN : N ≤ (m : ℕ) * (L : ℕ)) (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    walkPinningVisitedBlocks L A ⊆ Finset.Icc (1 : ℕ+) m := by
  intro i hi
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
  apply Finset.mem_Icc.mpr
  constructor
  · change (1 : ℕ) ≤ (k.val - 1) / (L : ℕ) + 1
    exact Nat.succ_le_succ (Nat.zero_le _)
  · change (k.val - 1) / (L : ℕ) + 1 ≤ (m : ℕ)
    exact physical_block_index_le L
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)
      ((Finset.mem_Icc.mp k.property).2.trans hN)

/-- A pattern outside the finite collection of possible visited sets has zero weight. -/
theorem walkPinningCoarsePartitionFunction_eq_zero_of_not_possible {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (z : ℝ) (L : ℕ+) (s : WalkSteps d N) (I : Finset ℕ+)
    (hI : I ∉ (Finset.univ : Finset (Finset ↥(Finset.Icc (1 : ℕ) N))).image
      (walkPinningVisitedBlocks L)) : walkPinningCoarsePartitionFunction hd hd3 z L s I = 0 := by
  unfold walkPinningCoarsePartitionFunction
  apply Finset.sum_eq_zero
  intro A _
  apply ite_eq_right
  intro h
  exact hI (Finset.mem_image.mpr ⟨A, Finset.mem_univ _, h.2⟩)

/-- The block endpoint constraint forces the final physical block to be included. -/
theorem walkPinningCoarsePartitionFunction_eq_zero_of_last_block_not_mem {d : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (z : ℝ) (m L : ℕ+)
    (s : WalkSteps d ((m : ℕ) * (L : ℕ))) (I : Finset ℕ+) (hI : m ∉ I) :
    walkPinningCoarsePartitionFunction hd hd3 z L s I = 0 := by
  have ht : (⟨(((m : ℕ) * (L : ℕ) - 1) / (L : ℕ) + 1), Nat.succ_pos _⟩ : ℕ+) = m :=
    Subtype.ext (physical_terminal_block m L)
  apply walkPinningCoarsePartitionFunction_eq_zero_of_terminal_block_not_mem hd hd3
    (Nat.mul_pos m.property L.property) z L s I
  exact fun hmem => hI (ht ▸ hmem)

/-- The source's finite block decomposition, with the terminal block retained. -/
theorem walkPinningRenewalConstrainedPartitionFunction_eq_terminal_block_sum {d : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (z : ℝ) (m L : ℕ+)
    (s : WalkSteps d ((m : ℕ) * (L : ℕ))) :
    walkPinningRenewalConstrainedPartitionFunction hd hd3 z s =
      ∑ I ∈ (Finset.Icc (1 : ℕ+) m).powerset.filter (fun I => m ∈ I),
        walkPinningCoarsePartitionFunction hd hd3 z L s I := by
  let H := (Finset.univ : Finset (Finset ↥(Finset.Icc (1 : ℕ) ((m : ℕ) * (L : ℕ))))).image
    (walkPinningVisitedBlocks L)
  have hH : H ⊆ (Finset.Icc (1 : ℕ+) m).powerset := by
    intro I hI
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hI
    exact Finset.mem_powerset.mpr (walkPinningVisitedBlocks_subset_blocks m L le_rfl A)
  calc
    _ = ∑ I ∈ H, walkPinningCoarsePartitionFunction hd hd3 z L s I :=
      walkPinningRenewalConstrainedPartitionFunction_eq_sum_coarse hd hd3 z L s
    _ = ∑ I ∈ (Finset.Icc (1 : ℕ+) m).powerset,
        walkPinningCoarsePartitionFunction hd hd3 z L s I :=
      Finset.sum_subset hH (fun I _ hI =>
        walkPinningCoarsePartitionFunction_eq_zero_of_not_possible hd hd3 z L s I hI)
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro I hI hn
      exact walkPinningCoarsePartitionFunction_eq_zero_of_last_block_not_mem hd hd3 z m L s I
        (fun hm => hn (Finset.mem_filter.mpr ⟨hI, hm⟩))

/-- The averaged fractional-moment bound keeps the terminal-block restriction. -/
theorem average_renewal_rpow_le_terminal_block_sum {d : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) {z γ : ℝ} (hz : 0 ≤ z) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (m L : ℕ+) :
    ((∑ s : WalkSteps d ((m : ℕ) * (L : ℕ)),
      (walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) ^ γ) /
      (2 * (d : ℝ)) ^ ((m : ℕ) * (L : ℕ))) ≤
      ∑ I ∈ (Finset.Icc (1 : ℕ+) m).powerset.filter (fun I => m ∈ I),
        ((∑ s : WalkSteps d ((m : ℕ) * (L : ℕ)),
          (walkPinningCoarsePartitionFunction hd hd3 z L s I) ^ γ) /
          (2 * (d : ℝ)) ^ ((m : ℕ) * (L : ℕ))) := by
  have hp (s : WalkSteps d ((m : ℕ) * (L : ℕ))) :
      (walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) ^ γ ≤
      ∑ I ∈ (Finset.Icc (1 : ℕ+) m).powerset.filter (fun I => m ∈ I),
        (walkPinningCoarsePartitionFunction hd hd3 z L s I) ^ γ := by
    rw [walkPinningRenewalConstrainedPartitionFunction_eq_terminal_block_sum hd hd3 z m L s]
    exact rpow_finset_sum_le_sum_rpow _ _
      (fun I _ => walkPinningCoarsePartitionFunction_nonneg hd hd3 hz L s I) hγ hγ1
  calc
    _ ≤ (∑ s : WalkSteps d ((m : ℕ) * (L : ℕ)),
        ∑ I ∈ (Finset.Icc (1 : ℕ+) m).powerset.filter (fun I => m ∈ I),
          (walkPinningCoarsePartitionFunction hd hd3 z L s I) ^ γ) /
        (2 * (d : ℝ)) ^ ((m : ℕ) * (L : ℕ)) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun s _ => hp s)) (pow_nonneg (by positivity) _)
    _ = _ := by rw [Finset.sum_comm, Finset.sum_div]

/-- The logarithmic reward represents the given nonnegative renewal parameter exactly. -/
theorem walkPinning_rescaled_parameter_log {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    {z : ℝ} (hz : 0 ≤ z) :
    (Real.exp (Real.log (1 + z / (walkCollisionGreenFunction hd).toReal)) - 1) *
      (walkCollisionGreenFunction hd).toReal = z := by
  have hG := walkCollisionGreenFunction_toReal_pos hd hd3
  rw [Real.exp_log (by positivity : 0 < 1 + z / (walkCollisionGreenFunction hd).toReal)]
  field_simp
  ring

theorem walkPinning_log_reward_pos {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    {z : ℝ} (hz : 0 < z) : 0 < Real.log (1 + z / (walkCollisionGreenFunction hd).toReal) := by
  apply Real.log_pos
  exact lt_add_of_pos_right 1 (div_pos hz (walkCollisionGreenFunction_toReal_pos hd hd3))

/-- The logarithmic parameterization preserves the original positive-time normalization. -/
theorem walkPinningRenewalConstrainedPartitionFunction_log_eq_original {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (hN : 0 < N) {z : ℝ} (hz : 0 ≤ z) (s : WalkSteps d N) :
    walkPinningRenewalConstrainedPartitionFunction hd hd3 z s =
      (1 - Real.exp (-Real.log (1 + z / (walkCollisionGreenFunction hd).toReal))) *
        walkPinningConstrainedPartitionFunction hd
          (Real.log (1 + z / (walkCollisionGreenFunction hd).toReal)) s := by
  have h := walkPinningRenewalConstrainedPartitionFunction_eq_original hd hd3 hN
    (Real.log (1 + z / (walkCollisionGreenFunction hd).toReal)) s
  rw [walkPinning_rescaled_parameter_log hd hd3 hz] at h
  exact h

/-- All real powers of the positive functions obey the same fixed scalar relation. -/
theorem average_renewal_rpow_eq_scaled_constrained {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (hN : 0 < N) {z : ℝ} (hz : 0 < z) (γ : ℝ) :
    ((∑ s : WalkSteps d N, (walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) ^ γ) /
      (2 * (d : ℝ)) ^ N) =
    (1 - Real.exp (-Real.log (1 + z / (walkCollisionGreenFunction hd).toReal))) ^ γ *
      ((∑ s : WalkSteps d N, (walkPinningConstrainedPartitionFunction hd
        (Real.log (1 + z / (walkCollisionGreenFunction hd).toReal)) s) ^ γ) / (2 * (d : ℝ)) ^ N) := by
  have hh := walkPinning_log_reward_pos hd hd3 hz
  have hk : 0 ≤ 1 - Real.exp (-Real.log (1 + z / (walkCollisionGreenFunction hd).toReal)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh.le))
  have hp (s : WalkSteps d N) :
      (walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) ^ γ =
      (1 - Real.exp (-Real.log (1 + z / (walkCollisionGreenFunction hd).toReal))) ^ γ *
        (walkPinningConstrainedPartitionFunction hd
          (Real.log (1 + z / (walkCollisionGreenFunction hd).toReal)) s) ^ γ := by
    rw [walkPinningRenewalConstrainedPartitionFunction_log_eq_original hd hd3 hN hz.le]
    exact Real.mul_rpow hk (walkPinningConstrainedPartitionFunction_pos hd _ s).le
  rw [Finset.sum_congr rfl (fun s _ => hp s), ← Finset.mul_sum, mul_div_assoc]

/-- A summable renewal-moment estimate above parameter one supplies the frozen
threshold conclusion. The summability input remains explicit in this ordinary assembly lemma. -/
theorem constrained_moments_summable_at_threshold_of_renewal {d : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) {z γ : ℝ} (hz : 1 < z) (hγ : 0 < γ)
    (hs : Summable (fun n : ℕ+ =>
      (∑ s : WalkSteps d (n : ℕ), Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) γ) /
        (2 * (d : ℝ)) ^ (n : ℕ))) :
    Summable (fun n : ℕ+ =>
      (∑ s : WalkSteps d (n : ℕ), Real.rpow (walkPinningConstrainedPartitionFunction hd
        (Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹)) s) γ) /
        (2 * (d : ℝ)) ^ (n : ℕ)) := by
  let h := Real.log (1 + z / (walkCollisionGreenFunction hd).toReal)
  let c := 1 - Real.exp (-h)
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (walkPinning_log_reward_pos hd hd3 hz0)))
  have hcp : c ^ γ ≠ 0 := (Real.rpow_pos_of_pos hc γ).ne'
  have hs' : Summable (fun n : ℕ+ =>
      (∑ s : WalkSteps d (n : ℕ), (walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) ^ γ) /
        (2 * (d : ℝ)) ^ (n : ℕ)) := by simpa only [Real.rpow_eq_pow] using hs
  have hh : Summable (fun n : ℕ+ =>
      (∑ s : WalkSteps d (n : ℕ), (walkPinningConstrainedPartitionFunction hd h s) ^ γ) /
        (2 * (d : ℝ)) ^ (n : ℕ)) := by
    apply (hs'.mul_left ((c ^ γ)⁻¹)).congr
    intro n
    have he := average_renewal_rpow_eq_scaled_constrained (N := (n : ℕ)) hd hd3 n.property hz0 γ
    calc
      _ = (c ^ γ)⁻¹ * (c ^ γ * ((∑ s : WalkSteps d (n : ℕ),
          (walkPinningConstrainedPartitionFunction hd h s) ^ γ) / (2 * (d : ℝ)) ^ (n : ℕ))) :=
        congrArg (fun a : ℝ => (c ^ γ)⁻¹ * a) he
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hcp, one_mul]
  have hG := walkCollisionGreenFunction_toReal_pos hd hd3
  have hrat : (walkCollisionGreenFunction hd).toReal⁻¹ ≤ z / (walkCollisionGreenFunction hd).toReal := by
    simpa only [one_div] using div_le_div_of_nonneg_right hz.le hG.le
  have hh0 : Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹) ≤ h :=
    Real.log_le_log (by positivity) (add_le_add le_rfl hrat)
  apply summable_constrained_rpow_mono hd hh0 hγ.le
  simpa only [Real.rpow_eq_pow] using hh

/-- A block-endpoint renewal estimate also suffices, because matching suffixes
have already transferred original constrained moments to every positive time. -/
theorem constrained_moments_summable_at_threshold_of_block_renewal {d : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) {z γ : ℝ} (hz : 1 < z) (hγ : 0 < γ) (L : ℕ+)
    (hs : Summable (fun m : ℕ =>
      (∑ s : WalkSteps d ((m + 1) * (L : ℕ)),
        Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) γ) /
        (2 * (d : ℝ)) ^ ((m + 1) * (L : ℕ)))) :
    Summable (fun n : ℕ+ =>
      (∑ s : WalkSteps d (n : ℕ), Real.rpow (walkPinningConstrainedPartitionFunction hd
        (Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹)) s) γ) /
        (2 * (d : ℝ)) ^ (n : ℕ)) := by
  let h := Real.log (1 + z / (walkCollisionGreenFunction hd).toReal)
  let c := 1 - Real.exp (-h)
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (walkPinning_log_reward_pos hd hd3 hz0)))
  have hcp : c ^ γ ≠ 0 := (Real.rpow_pos_of_pos hc γ).ne'
  have hs' : Summable (fun m : ℕ =>
      (∑ s : WalkSteps d ((m + 1) * (L : ℕ)),
        (walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) ^ γ) /
        (2 * (d : ℝ)) ^ ((m + 1) * (L : ℕ))) := by simpa only [Real.rpow_eq_pow] using hs
  have hb : Summable (fun m : ℕ =>
      (∑ s : WalkSteps d ((m + 1) * (L : ℕ)),
        (walkPinningConstrainedPartitionFunction hd h s) ^ γ) /
        (2 * (d : ℝ)) ^ ((m + 1) * (L : ℕ))) := by
    apply (hs'.mul_left ((c ^ γ)⁻¹)).congr
    intro m
    have he := average_renewal_rpow_eq_scaled_constrained (N := (m + 1) * (L : ℕ)) hd hd3
      (Nat.mul_pos (Nat.succ_pos m) L.property) hz0 γ
    calc
      _ = (c ^ γ)⁻¹ * (c ^ γ * ((∑ s : WalkSteps d ((m + 1) * (L : ℕ)),
          (walkPinningConstrainedPartitionFunction hd h s) ^ γ) / (2 * (d : ℝ)) ^ ((m + 1) * (L : ℕ)))) :=
        congrArg (fun a : ℝ => (c ^ γ)⁻¹ * a) he
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hcp, one_mul]
  have hall := summable_constrained_rpow_of_block_endpoints hd h hγ (L : ℕ) L.property hb
  have hG := walkCollisionGreenFunction_toReal_pos hd hd3
  have hrat : (walkCollisionGreenFunction hd).toReal⁻¹ ≤ z / (walkCollisionGreenFunction hd).toReal := by
    simpa only [one_div] using div_le_div_of_nonneg_right hz.le hG.le
  have hh0 : Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹) ≤ h :=
    Real.log_le_log (by positivity) (add_le_add le_rfl hrat)
  apply summable_constrained_rpow_mono hd hh0 hγ.le
  simpa only [Real.rpow_eq_pow] using hall

/-- The finite fractional-power form of Hölder's inequality. -/
theorem sum_mul_fractional_powers_le {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    (∑ i ∈ S, (a i) ^ γ * (b i) ^ (1 - γ)) ≤
      (∑ i ∈ S, a i) ^ γ * (∑ i ∈ S, b i) ^ (1 - γ) := by
  have ht := Real.inner_le_Lp_mul_Lq_of_nonneg S
    (Real.HolderConjugate.inv_one_sub_inv hγ hγ1)
    (fun i hi => Real.rpow_nonneg (ha i hi) γ)
    (fun i hi => Real.rpow_nonneg (hb i hi) (1 - γ))
  have hpowA : (∑ i ∈ S, ((a i) ^ γ) ^ γ⁻¹) = ∑ i ∈ S, a i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (ha i hi), mul_inv_cancel₀ hγ.ne', Real.rpow_one]
  have hpowB : (∑ i ∈ S, ((b i) ^ (1 - γ)) ^ (1 - γ)⁻¹) = ∑ i ∈ S, b i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hb i hi), mul_inv_cancel₀ (sub_pos.mpr hγ1).ne', Real.rpow_one]
  simpa only [hpowA, hpowB, one_div, inv_inv] using ht

/-- A strictly positive finite change weight gives the source's Hölder estimate.
No normalization of the change weight is assumed. -/
theorem sum_fractional_moment_le_change_weight {ι : Type*} (S : Finset ι)
    (F g : ι → ℝ) (hF : ∀ i ∈ S, 0 ≤ F i) (hg : ∀ i ∈ S, 0 < g i)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    (∑ i ∈ S, (F i) ^ γ) ≤
      (∑ i ∈ S, g i * F i) ^ γ * (∑ i ∈ S, (g i) ^ (-γ / (1 - γ))) ^ (1 - γ) := by
  have he (i : ι) (hi : i ∈ S) :
      (g i * F i) ^ γ * ((g i) ^ (-γ / (1 - γ))) ^ (1 - γ) = (F i) ^ γ := by
    rw [Real.mul_rpow (hg i hi).le (hF i hi), ← Real.rpow_mul (hg i hi).le,
      div_mul_cancel₀ _ (sub_pos.mpr hγ1).ne']
    calc
      _ = (F i) ^ γ * ((g i) ^ γ * (g i) ^ (-γ)) := by ring
      _ = (F i) ^ γ * (g i) ^ (γ + -γ) := by rw [Real.rpow_add (hg i hi)]
      _ = _ := by rw [add_neg_cancel, Real.rpow_zero, mul_one]
  have h := sum_mul_fractional_powers_le S (fun i => g i * F i)
    (fun i => (g i) ^ (-γ / (1 - γ)))
    (fun i hi => mul_nonneg (hg i hi).le (hF i hi))
    (fun i hi => Real.rpow_nonneg (hg i hi).le _) hγ hγ1
  rw [Finset.sum_congr rfl he] at h
  exact h

/-- Hölder's estimate for the actual finite uniform first-walk law. -/
theorem average_walk_fractional_moment_le_change_weight {d N : ℕ} (hd : 0 < d)
    (F g : WalkSteps d N → ℝ) (hF : ∀ s, 0 ≤ F s) (hg : ∀ s, 0 < g s)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    ((∑ s : WalkSteps d N, (F s) ^ γ) / (2 * (d : ℝ)) ^ N) ≤
      ((∑ s : WalkSteps d N, (g s) ^ (-γ / (1 - γ))) / (2 * (d : ℝ)) ^ N) ^ (1 - γ) *
      ((∑ s : WalkSteps d N, g s * F s) / (2 * (d : ℝ)) ^ N) ^ γ := by
  have hD : 0 < (2 * (d : ℝ)) ^ N := pow_pos (by positivity) _
  have hA : 0 ≤ ∑ s : WalkSteps d N, g s * F s :=
    Finset.sum_nonneg (fun s _ => mul_nonneg (hg s).le (hF s))
  have hB : 0 ≤ ∑ s : WalkSteps d N, (g s) ^ (-γ / (1 - γ)) :=
    Finset.sum_nonneg (fun s _ => Real.rpow_nonneg (hg s).le _)
  calc
    _ ≤ ((∑ s : WalkSteps d N, g s * F s) ^ γ *
        (∑ s : WalkSteps d N, (g s) ^ (-γ / (1 - γ))) ^ (1 - γ)) / (2 * (d : ℝ)) ^ N :=
      div_le_div_of_nonneg_right
        (sum_fractional_moment_le_change_weight Finset.univ F g (fun s _ => hF s) (fun s _ => hg s) hγ hγ1) hD.le
    _ = _ := by
      rw [Real.div_rpow hB hD.le, Real.div_rpow hA hD.le, div_mul_div_comm,
        ← Real.rpow_add hD, sub_add_cancel, Real.rpow_one]
      ring

end
end LeanPractice.PathOverlap.Internal
