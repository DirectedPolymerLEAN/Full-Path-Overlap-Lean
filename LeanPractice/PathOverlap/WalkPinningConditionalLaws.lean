module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TiltedExpectation
public import LeanPractice.PathOverlap.Frozen.WalkPinning.ConditionalRenewalExpectation
public import LeanPractice.PathOverlap.WalkPinningChangeWeight
public import Drafts.PathOverlap.Providers.WalkPinningQuadraticSecondMoment
public import Drafts.PathOverlap.Providers.WalkPinningCoarseAnnealedIdentity
import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Tactic

/-! Finite-law identities and cutoff estimates for the change of measure.
The proofs cover the normalization, linearity and monotonicity of the tilted
and conditional renewal expectations, and the decomposition of the mean and
variance for one block. -/

open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal
public section

/-- Every prescribed finite renewal chain has strictly positive reference mass. -/
theorem renewal_chain_weight_pos {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    0 < renewalChainWeight
      (fun n => walkCollisionProbability hd n / (walkCollisionGreenFunction hd).toReal) A := by
  apply Finset.prod_pos
  intro k _
  exact div_pos (walkCollisionProbability_pos hd _)
    (walkCollisionGreenFunction_toReal_pos hd hd3)

/-- The Green-function factors cancel in the actual fixed-renewal density. -/
theorem marked_weight_div_chain_eq_product {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (s : WalkSteps d N) (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    walkPinningMarkedWeight hd hd3 1 s A /
        renewalChainWeight
          (fun n => walkCollisionProbability hd n / (walkCollisionGreenFunction hd).toReal) A =
      ∏ k ∈ A,
        simpleWalkTransitionProbability hd
          (k.val - (walkPinningPreviousMarkedTime A k).val)
          (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
            walkPositionAt hd s (walkPinningPreviousMarkedTime A k).val
              (Nat.le_of_lt_succ (walkPinningPreviousMarkedTime A k).isLt)) /
          walkCollisionProbability hd (k.val - (walkPinningPreviousMarkedTime A k).val) := by
  unfold walkPinningMarkedWeight renewalChainWeight
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [div_mul_eq_mul_div, one_mul,
    div_div_div_cancel_right₀ (walkCollisionGreenFunction_toReal_pos hd hd3).ne']

/-- The finite fixed-renewal density has average one, with no normalization premise. -/
theorem average_transition_ratio_product {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    (∑ s : WalkSteps d N,
      ∏ k ∈ A,
        simpleWalkTransitionProbability hd
          (k.val - (walkPinningPreviousMarkedTime A k).val)
          (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
            walkPositionAt hd s (walkPinningPreviousMarkedTime A k).val
              (Nat.le_of_lt_succ (walkPinningPreviousMarkedTime A k).isLt)) /
          walkCollisionProbability hd (k.val - (walkPinningPreviousMarkedTime A k).val)) /
        (2 * (d : ℝ)) ^ N = 1 := by
  simp_rw [← marked_weight_div_chain_eq_product hd hd3]
  rw [← Finset.sum_div, div_right_comm, average_marked_weight_one,
    div_self (renewal_chain_weight_pos hd hd3 A).ne']

/-- The same explicit formula, divided by the number of walks, sums to one. -/
theorem sum_transition_ratio_mass {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    (∑ s : WalkSteps d N,
      (∏ k ∈ A,
        simpleWalkTransitionProbability hd
          (k.val - (walkPinningPreviousMarkedTime A k).val)
          (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
            walkPositionAt hd s (walkPinningPreviousMarkedTime A k).val
              (Nat.le_of_lt_succ (walkPinningPreviousMarkedTime A k).isLt)) /
          walkCollisionProbability hd (k.val - (walkPinningPreviousMarkedTime A k).val)) /
        (2 * (d : ℝ)) ^ N) = 1 := by
  rw [← Finset.sum_div]
  exact average_transition_ratio_product hd hd3 A

/-- The explicit finite path mass is nonnegative even at zero horizon. -/
theorem transition_ratio_mass_nonneg {d N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    0 ≤ (∏ k ∈ A,
      simpleWalkTransitionProbability hd
        (k.val - (walkPinningPreviousMarkedTime A k).val)
        (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
          walkPositionAt hd s (walkPinningPreviousMarkedTime A k).val
            (Nat.le_of_lt_succ (walkPinningPreviousMarkedTime A k).isLt)) /
        walkCollisionProbability hd (k.val - (walkPinningPreviousMarkedTime A k).val)) /
      (2 * (d : ℝ)) ^ N := by
  apply div_nonneg _ (pow_nonneg (by positivity) N)
  apply Finset.prod_nonneg
  intro k _
  exact div_nonneg (simpleWalkTransitionProbability_nonneg hd _ _)
    (walkCollisionProbability_pos hd _).le

/-- The weight equals one at cutoff equality, giving the non-strict lower-tail event. -/
theorem weighted_cutoff_le {ι : Type*} [Fintype ι] (p F : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) {ε K : ℝ} (hε : 0 ≤ ε) :
    (∑ i, p i * (if K < F i then ε else 1)) ≤
      ε * (∑ i, p i) + ∑ i, if F i ≤ K then p i else 0 := by
  have hpoint (i : ι) : p i * (if K < F i then ε else 1) ≤
      ε * p i + (if F i ≤ K then p i else 0) := by
    by_cases h : K < F i
    · simp only [ite_eq_left h, ite_eq_right (not_le.mpr h), add_zero]
      exact le_of_eq (mul_comm _ _)
    · have hle : F i ≤ K := le_of_not_gt h
      simp only [ite_eq_right h, ite_eq_left hle, mul_one]
      exact le_add_of_nonneg_left (mul_nonneg hε (hp i))
  calc
    _ ≤ ∑ i, (ε * p i + (if F i ≤ K then p i else 0)) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- A finite one-sided second-moment estimate; no normalization is needed. -/
theorem weighted_lower_tail_le_second_moment {ι : Type*} [Fintype ι]
    (p F : ι → ℝ) (hp : ∀ i, 0 ≤ p i) {μ K : ℝ} (hK : K < μ) :
    (∑ i, if F i ≤ K then p i else 0) ≤
      (∑ i, p i * (F i - μ) ^ 2) / (μ - K) ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hK))).mpr
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : F i ≤ K
  · rw [ite_eq_left h]
    have hs : (μ - K) ^ 2 ≤ (F i - μ) ^ 2 := by
      calc
        _ ≤ (μ - F i) ^ 2 :=
          pow_le_pow_left₀ (sub_pos.mpr hK).le (sub_le_sub_left h μ) 2
        _ = _ := sub_sq_comm μ (F i)
    exact mul_le_mul_of_nonneg_left hs (hp i)
  · rw [ite_eq_right h, zero_mul]
    exact mul_nonneg (hp i) (sq_nonneg _)

/-- For a normalized finite mass, the cutoff estimate has its source form. -/
theorem weighted_cutoff_le_of_sum_eq_one {ι : Type*} [Fintype ι]
    (p F : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    {ε K : ℝ} (hε : 0 ≤ ε) :
    (∑ i, p i * (if K < F i then ε else 1)) ≤
      ε + ∑ i, if F i ≤ K then p i else 0 := by
  simpa only [hsum, mul_one] using weighted_cutoff_le p F hp (K := K) hε

/-- Combining the cutoff split and finite Chebyshev estimate. -/
theorem weighted_cutoff_le_second_moment {ι : Type*} [Fintype ι]
    (p F : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    {ε K μ : ℝ} (hε : 0 ≤ ε) (hK : K < μ) :
    (∑ i, p i * (if K < F i then ε else 1)) ≤
      ε + (∑ i, p i * (F i - μ) ^ 2) / (μ - K) ^ 2 := by
  calc
    _ ≤ ε + ∑ i, if F i ≤ K then p i else 0 :=
      weighted_cutoff_le_of_sum_eq_one p F hp hsum hε
    _ ≤ _ := add_le_add (le_refl ε) (weighted_lower_tail_le_second_moment p F hp hK)

/-- Actual producer-to-consumer application for the explicit walk mass.
The deviation estimate is valid for any center above the cutoff. -/
theorem transition_ratio_cutoff_bound {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (F : WalkSteps d N → ℝ)
    {ε K μ : ℝ} (hε : 0 ≤ ε) (hK : K < μ) :
    let p : WalkSteps d N → ℝ := fun s =>
      (∏ k ∈ A,
        simpleWalkTransitionProbability hd
          (k.val - (walkPinningPreviousMarkedTime A k).val)
          (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
            walkPositionAt hd s (walkPinningPreviousMarkedTime A k).val
              (Nat.le_of_lt_succ (walkPinningPreviousMarkedTime A k).isLt)) /
          walkCollisionProbability hd (k.val - (walkPinningPreviousMarkedTime A k).val)) /
        (2 * (d : ℝ)) ^ N
    (∑ s, p s * (if K < F s then ε else 1)) ≤
      ε + (∑ s, p s * (F s - μ) ^ 2) / (μ - K) ^ 2 := by
  exact weighted_cutoff_le_second_moment _ F
    (fun s => transition_ratio_mass_nonneg hd s A)
    (sum_transition_ratio_mass hd hd3 A) hε hK

/-- The parameter contributes exactly one factor for each selected renewal time. -/
theorem marked_weight_parameter_factor {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (z : ℝ) (s : WalkSteps d N) (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    walkPinningMarkedWeight hd hd3 z s A =
      z ^ A.card * walkPinningMarkedWeight hd hd3 1 s A := by
  calc
    _ = ∏ k ∈ A, z * ((1 / (walkCollisionGreenFunction hd).toReal) *
        simpleWalkTransitionProbability hd
          (k.val - (walkPinningPreviousMarkedTime A k).val)
          (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
            walkPositionAt hd s (walkPinningPreviousMarkedTime A k).val
              (Nat.le_of_lt_succ (walkPinningPreviousMarkedTime A k).isLt))) := by
      unfold walkPinningMarkedWeight
      apply Finset.prod_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      rfl
/-- Inserting a last selected time contributes its one normalized transition. -/
theorem tilted_mass_insert_largest {d N : ℕ} (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (k : ↥(Finset.Icc (1 : ℕ) N))
    (hmax : ∀ j ∈ A, j.val < k.val)
    (hA : ∀ j ∈ insert k A, a.val < j.val) (s : WalkSteps d N) :
    walkPinningTiltedWalkMass hd a (insert k A) hA s =
      (simpleWalkTransitionProbability hd
        (k.val - (max a (walkPinningPreviousMarkedTime A k)).val)
        (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
          walkPositionAt hd s (max a (walkPinningPreviousMarkedTime A k)).val
            (Nat.le_of_lt_succ (max a (walkPinningPreviousMarkedTime A k)).isLt)) /
        walkCollisionProbability hd
          (k.val - (max a (walkPinningPreviousMarkedTime A k)).val)) *
      walkPinningTiltedWalkMass hd a A
        (fun j hj => hA j (Finset.mem_insert_of_mem hj)) s := by
  have hk : k ∉ A := fun hk => (lt_irrefl k.val) (hmax k hk)
  unfold walkPinningTiltedWalkMass
  dsimp only
  rw [Finset.prod_insert hk]
  have he : (∏ j ∈ A,
      simpleWalkTransitionProbability hd
        (j.val - (max a (walkPinningPreviousMarkedTime (insert k A) j)).val)
        (walkPositionAt hd s j.val (Finset.mem_Icc.mp j.property).2 -
          walkPositionAt hd s (max a (walkPinningPreviousMarkedTime (insert k A) j)).val
            (Nat.le_of_lt_succ (max a (walkPinningPreviousMarkedTime (insert k A) j)).isLt)) /
        walkCollisionProbability hd
          (j.val - (max a (walkPinningPreviousMarkedTime (insert k A) j)).val)) =
      ∏ j ∈ A,
      simpleWalkTransitionProbability hd
        (j.val - (max a (walkPinningPreviousMarkedTime A j)).val)
        (walkPositionAt hd s j.val (Finset.mem_Icc.mp j.property).2 -
          walkPositionAt hd s (max a (walkPinningPreviousMarkedTime A j)).val
            (Nat.le_of_lt_succ (max a (walkPinningPreviousMarkedTime A j)).isLt)) /
        walkCollisionProbability hd
          (j.val - (max a (walkPinningPreviousMarkedTime A j)).val) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [walkPinningPreviousMarkedTime_insert_of_le A k j (hmax j hj).le]
  have hpos :
      walkPositionAt hd s (max a (walkPinningPreviousMarkedTime (insert k A) k)).val
        (Nat.le_of_lt_succ (max a (walkPinningPreviousMarkedTime (insert k A) k)).isLt) =
      walkPositionAt hd s (max a (walkPinningPreviousMarkedTime A k)).val
        (Nat.le_of_lt_succ (max a (walkPinningPreviousMarkedTime A k)).isLt) :=
    walkPositionAt_congr_time hd s _ _
      (congrArg Fin.val (congrArg (max a)
        (walkPinningPreviousMarkedTime_insert_of_le A k k le_rfl)))
  rw [he, hpos]
  simp only [walkPinningPreviousMarkedTime_insert_of_le A k k le_rfl, mul_div_assoc]

/-- The mean of a single likelihood ratio is one in every positive dimension. -/
theorem average_transition_ratio_at_endpoint {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (∑ s : WalkSteps d n,
      simpleWalkTransitionProbability hd n (walkPositionAt hd s n le_rfl) /
        walkCollisionProbability hd n) / (2 * (d : ℝ)) ^ n = 1 := by
  rw [← Finset.sum_div, div_right_comm, average_transition_at_endpoint,
    div_self (walkCollisionProbability_pos hd n).ne']

/-- The modified law leaves every function of the past up to its base unchanged. -/
theorem tilted_expectation_prefix {d N : ℕ} (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (H : WalkSteps d a.val → ℝ) :
    (∑ s : WalkSteps d N, walkPinningTiltedWalkMass hd a A hA s *
      H (fun j => s (Fin.castLE (Nat.le_of_lt_succ a.isLt) j))) =
      (∑ v : WalkSteps d a.val, H v) / (2 * (d : ℝ)) ^ a.val := by
  revert hA
  induction A using Finset.induction_on_max with
  | empty =>
    intro hA
    simp only [walkPinningTiltedWalkMass, Finset.prod_empty, one_div_mul_eq_div]
    rw [← Finset.sum_div]
    exact average_walk_prefix_le hd (Nat.le_of_lt_succ a.isLt) H
  | insert k A hmax ih =>
    intro hA
    have hmax' : ∀ j ∈ A, j.val < k.val := fun j hj => hmax j hj
    have hA' : ∀ j ∈ A, a.val < j.val := fun j hj => hA j (Finset.mem_insert_of_mem hj)
    let M := max a.val (A.sup (fun j => j.val))
    have hAM : a.val ≤ M := Nat.le_max_left _ _
    have hMN : M ≤ N := max_le (Nat.le_of_lt_succ a.isLt)
      (Finset.sup_le (fun j _ => (Finset.mem_Icc.mp j.property).2))
    have hMk : M < k.val := max_lt (hA k (Finset.mem_insert_self _ _))
      ((Finset.sup_lt_iff (Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Finset.mem_Icc.mp k.property).1)).2 hmax')
    have hkN : k.val ≤ N := (Finset.mem_Icc.mp k.property).2
    have hjM (j : A) : j.val.val ≤ M :=
      (Finset.le_sup (f := fun j => j.val) j.property).trans (Nat.le_max_right _ _)
    have hpM (j : A) : max a.val (walkPinningPreviousMarkedTime A j.val).val ≤ M :=
      max_le hAM ((walkPinningPreviousMarkedTime_lt A j.val).le.trans (hjM j))
    let F (v : WalkSteps d M) : ℝ :=
      (∏ j : A,
        simpleWalkTransitionProbability hd
          (j.val.val - max a.val (walkPinningPreviousMarkedTime A j.val).val)
          (walkPositionAt hd v j.val.val (hjM j) -
            walkPositionAt hd v (max a.val (walkPinningPreviousMarkedTime A j.val).val) (hpM j)) /
          walkCollisionProbability hd
            (j.val.val - max a.val (walkPinningPreviousMarkedTime A j.val).val)) *
        H (fun j => v (Fin.castLE hAM j))
    have hw (u : WalkSteps d N) :
        walkPinningTiltedWalkMass hd a A hA' u *
          H (fun j => u (Fin.castLE (Nat.le_of_lt_succ a.isLt) j)) =
        F (fun j => u (Fin.castLE hMN j)) / (2 * (d : ℝ)) ^ N := by
      unfold walkPinningTiltedWalkMass
      dsimp only
      rw [← Finset.prod_coe_sort A, div_mul_eq_mul_div]
      dsimp only [F]
      apply congrArg (fun x : ℝ => x / (2 * (d : ℝ)) ^ N)
      apply congrArg₂ (fun x y : ℝ => x * y)
      · apply Finset.prod_congr rfl
        intro j _
        rw [walkPositionAt_prefix hd hMN u j.val.val (hjM j),
          walkPositionAt_prefix hd hMN u
            (max a.val (walkPinningPreviousMarkedTime A j.val).val) (hpM j)]
        rfl
      · rfl
    have hmean : (∑ v : WalkSteps d M, F v) / (2 * (d : ℝ)) ^ M =
        (∑ v : WalkSteps d a.val, H v) / (2 * (d : ℝ)) ^ a.val := by
      calc
        _ = (∑ u : WalkSteps d N, F (fun j => u (Fin.castLE hMN j))) /
            (2 * (d : ℝ)) ^ N := (average_walk_prefix_le hd hMN F).symm
        _ = ∑ u : WalkSteps d N, walkPinningTiltedWalkMass hd a A hA' u *
            H (fun j => u (Fin.castLE (Nat.le_of_lt_succ a.isLt) j)) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl (fun u _ => (hw u).symm)
        _ = _ := ih hA'
    have hp : (max a (walkPinningPreviousMarkedTime A k)).val = M := by
      rw [Fin.val_max]
      apply congrArg (max a.val)
      change (A.filter (fun j => j.val < k.val)).sup (fun j => j.val) = _
      rw [Finset.filter_eq_self.mpr hmax']
    have hpos (u : WalkSteps d N) :
        walkPositionAt hd u (max a (walkPinningPreviousMarkedTime A k)).val
          (Nat.le_of_lt_succ (max a (walkPinningPreviousMarkedTime A k)).isLt) =
        walkPositionAt hd u M hMN := walkPositionAt_congr_time hd u _ _ hp
    let T (x : LatticeSite d) : ℝ :=
      simpleWalkTransitionProbability hd (k.val - M) x / walkCollisionProbability hd (k.val - M)
    have hpoint (u : WalkSteps d N) :
        walkPinningTiltedWalkMass hd a (insert k A) hA u *
          H (fun j => u (Fin.castLE (Nat.le_of_lt_succ a.isLt) j)) =
        (F (fun j => u (Fin.castLE hMN j)) *
          T (walkPositionAt hd u k.val hkN - walkPositionAt hd u M hMN)) /
          (2 * (d : ℝ)) ^ N := by
      rw [tilted_mass_insert_largest hd a A k hmax' hA u, mul_assoc, hw, hpos, hp]
      dsimp only [T]
      ring
    calc
      _ = (∑ u : WalkSteps d N,
          F (fun j => u (Fin.castLE hMN j)) *
            T (walkPositionAt hd u k.val hkN - walkPositionAt hd u M hMN)) /
            (2 * (d : ℝ)) ^ N := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun u _ => hpoint u)
      _ = ((∑ v : WalkSteps d M, F v) / (2 * (d : ℝ)) ^ M) *
          ((∑ v : WalkSteps d (k.val - M), T (walkPositionAt hd v (k.val - M) le_rfl)) /
            (2 * (d : ℝ)) ^ (k.val - M)) :=
        average_walk_prefix_increment_le hd hMk.le hkN F T
      _ = _ := by
        rw [hmean]
        have ht : ((∑ v : WalkSteps d (k.val - M), T (walkPositionAt hd v (k.val - M) le_rfl)) /
            (2 * (d : ℝ)) ^ (k.val - M)) = 1 :=
          average_transition_ratio_at_endpoint hd (k.val - M)
        rw [ht, mul_one]

/-- The literal modified path masses are nonnegative throughout their domain. -/
theorem tilted_mass_nonneg {d N : ℕ} (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (s : WalkSteps d N) :
    0 ≤ walkPinningTiltedWalkMass hd a A hA s := by
  unfold walkPinningTiltedWalkMass
  apply div_nonneg _ (pow_nonneg (by positivity) N)
  apply Finset.prod_nonneg
  intro k _
  exact div_nonneg (simpleWalkTransitionProbability_nonneg hd _ _)
    (walkCollisionProbability_pos hd _).le

/-- Normalization is proved for every positive dimension, base and finite horizon. -/
theorem tilted_mass_sum {d N : ℕ} (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) :
    (∑ s : WalkSteps d N, walkPinningTiltedWalkMass hd a A hA s) = 1 := by
  have h := tilted_expectation_prefix hd a A hA (fun _ => (1 : ℝ))
  have hden : (2 * (d : ℝ)) ^ a.val ≠ 0 := pow_ne_zero _ (by positivity)
  simpa only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_walkSteps, div_self hden] using h

/-- Constants have their usual expectation under the actual normalized law. -/
theorem tilted_expectation_const {d N : ℕ} (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (c : ℝ) :
    walkPinningTiltedExpectation hd a A hA (fun _ => c) = c := by
  unfold walkPinningTiltedExpectation
  rw [← Finset.sum_mul, tilted_mass_sum, one_mul]

/-- Addition of observables is preserved by finite expectation. -/
theorem tilted_expectation_add {d N : ℕ} (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (F G : WalkSteps d N → ℝ) :
    walkPinningTiltedExpectation hd a A hA (fun s => F s + G s) =
      walkPinningTiltedExpectation hd a A hA F +
        walkPinningTiltedExpectation hd a A hA G := by
  simp only [walkPinningTiltedExpectation, mul_add, Finset.sum_add_distrib]

/-- Subtraction of observables is preserved by finite expectation. -/
theorem tilted_expectation_sub {d N : ℕ} (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (F G : WalkSteps d N → ℝ) :
    walkPinningTiltedExpectation hd a A hA (fun s => F s - G s) =
      walkPinningTiltedExpectation hd a A hA F -
        walkPinningTiltedExpectation hd a A hA G := by
  simp only [walkPinningTiltedExpectation, mul_sub, Finset.sum_sub_distrib]

/-- Real constants can be taken out of finite expectation. -/
theorem tilted_expectation_mul_const {d N : ℕ} (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (F : WalkSteps d N → ℝ) (c : ℝ) :
    walkPinningTiltedExpectation hd a A hA (fun s => F s * c) =
      walkPinningTiltedExpectation hd a A hA F * c := by
  simp only [walkPinningTiltedExpectation, ← mul_assoc, Finset.sum_mul]

/-- Nonnegative observables have nonnegative finite expectation. -/
theorem tilted_expectation_nonneg {d N : ℕ} (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (F : WalkSteps d N → ℝ)
    (hF : ∀ s, 0 ≤ F s) :
    0 ≤ walkPinningTiltedExpectation hd a A hA F := by
  exact Finset.sum_nonneg (fun s _ => mul_nonneg (tilted_mass_nonneg hd a A hA s) (hF s))

/-- Pointwise comparison passes through the actual nonnegative path law. -/
theorem tilted_expectation_mono {d N : ℕ} (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (F G : WalkSteps d N → ℝ)
    (hFG : ∀ s, F s ≤ G s) :
    walkPinningTiltedExpectation hd a A hA F ≤
      walkPinningTiltedExpectation hd a A hA G := by
  exact Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hFG s)
    (tilted_mass_nonneg hd a A hA s))

/-- The second moment about an arbitrary center has the usual finite expansion. -/
theorem tilted_expectation_square_sub {d N : ℕ} (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (F : WalkSteps d N → ℝ) (c : ℝ) :
    walkPinningTiltedExpectation hd a A hA (fun s => (F s - c) ^ 2) =
      walkPinningTiltedExpectation hd a A hA (fun s => F s ^ 2) -
        2 * walkPinningTiltedExpectation hd a A hA F * c + c ^ 2 := by
  have hp (s : WalkSteps d N) : (F s - c) ^ 2 = F s ^ 2 - F s * (2 * c) + c ^ 2 := by
    ring
  simp_rw [hp]
  rw [tilted_expectation_add, tilted_expectation_sub,
    tilted_expectation_mul_const, tilted_expectation_const]
  ring

/-- Variance is the second moment minus the square of the mean, without extra premises. -/
theorem tilted_expectation_centered_square {d N : ℕ} (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (F : WalkSteps d N → ℝ) :
    walkPinningTiltedExpectation hd a A hA
        (fun s => (F s - walkPinningTiltedExpectation hd a A hA F) ^ 2) =
      walkPinningTiltedExpectation hd a A hA (fun s => F s ^ 2) -
        (walkPinningTiltedExpectation hd a A hA F) ^ 2 := by
  rw [tilted_expectation_square_sub]
  ring

/-- The cutoff bound consumes the actual nonnegative, normalized mass.
The center is arbitrary and need only lie strictly above the cutoff. -/
theorem tilted_expectation_cutoff_bound {d N : ℕ} (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (F : WalkSteps d N → ℝ)
    {ε K μ : ℝ} (hε : 0 ≤ ε) (hK : K < μ) :
    walkPinningTiltedExpectation hd a A hA (fun s => if K < F s then ε else 1) ≤
      ε + walkPinningTiltedExpectation hd a A hA (fun s => (F s - μ) ^ 2) /
        (μ - K) ^ 2 := by
  exact weighted_cutoff_le_second_moment _ F
    (fun s => tilted_mass_nonneg hd a A hA s) (tilted_mass_sum hd a A hA) hε hK

/-- At base zero the new literal mass is the previously checked marked density. -/
theorem tilted_mass_zero_eq_marked_density {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (hA : ∀ k ∈ A, (0 : ℕ) < k.val)
    (s : WalkSteps d N) :
    walkPinningTiltedWalkMass hd (0 : Fin (N + 1)) A hA s =
      (walkPinningMarkedWeight hd hd3 1 s A /
        renewalChainWeight
          (fun n => walkCollisionProbability hd n / (walkCollisionGreenFunction hd).toReal) A) /
        (2 * (d : ℝ)) ^ N := by
  rw [marked_weight_div_chain_eq_product]
  unfold walkPinningTiltedWalkMass
  dsimp only
  apply congrArg (fun x : ℝ => x / (2 * (d : ℝ)) ^ N)
  apply Finset.prod_congr rfl
  intro k _
  have hpos :
      walkPositionAt hd s (max (0 : Fin (N + 1)) (walkPinningPreviousMarkedTime A k)).val
        (Nat.le_of_lt_succ (max (0 : Fin (N + 1)) (walkPinningPreviousMarkedTime A k)).isLt) =
      walkPositionAt hd s (walkPinningPreviousMarkedTime A k).val
        (Nat.le_of_lt_succ (walkPinningPreviousMarkedTime A k).isLt) :=
    walkPositionAt_congr_time hd s _ _
      (congrArg Fin.val (max_eq_right (Fin.zero_le (walkPinningPreviousMarkedTime A k))))
  rw [hpos]
  simp only [max_eq_right (Fin.zero_le (walkPinningPreviousMarkedTime A k))]

/-- A finite observable under the new law equals its original density-weighted average. -/
theorem tilted_expectation_marked_average {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (hA : ∀ k ∈ A, (0 : ℕ) < k.val)
    (F : WalkSteps d N → ℝ) :
    walkPinningTiltedExpectation hd (0 : Fin (N + 1)) A hA F *
      renewalChainWeight
        (fun n => walkCollisionProbability hd n / (walkCollisionGreenFunction hd).toReal) A =
      (∑ s : WalkSteps d N, walkPinningMarkedWeight hd hd3 1 s A * F s) /
        (2 * (d : ℝ)) ^ N := by
  unfold walkPinningTiltedExpectation
  rw [Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  rw [tilted_mass_zero_eq_marked_density hd hd3]
  have h := (renewal_chain_weight_pos hd hd3 A).ne'
  field_simp
/-- Each simple-walk increment has squared Euclidean length one. -/
theorem realStepDot_self {d : ℕ} (v : Fin d × Bool) : realStepDot v v = 1 := by
  rw [realStepDot_eq, ite_eq_left rfl]
  cases h : v.2 <;> norm_num only [h, Bool.false_eq_true, ite_false, ite_true, neg_mul_neg, one_mul]

/-- Permuting the stored increments leaves the physical endpoint unchanged. -/
theorem walk_endpoint_reindex {d N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) (e : Equiv.Perm (Fin N)) :
    walkPositionAt hd (fun i => s (e i)) N le_rfl = walkPositionAt hd s N le_rfl := by
  rw [walkPositionAt_endpoint_sum, walkPositionAt_endpoint_sum]
  exact Equiv.sum_comp e (fun i => stepDisplacement (s i))

/-- Reindexing increments preserves the complete returning-walk sum. -/
theorem sum_return_bridge_reindex {d N : ℕ} (hd : 0 < d)
    (e : Equiv.Perm (Fin N)) (F : WalkSteps d N → ℝ) :
    (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0 then F (fun i => s (e i)) else 0) =
      ∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0 then F s else 0 := by
  let E : WalkSteps d N ≃ WalkSteps d N := Equiv.arrowCongr e.symm (Equiv.refl _)
  have he := E.sum_comp (fun s => if walkPositionAt hd s N le_rfl = 0 then F s else (0 : ℝ))
  calc
    _ = ∑ s : WalkSteps d N,
        if walkPositionAt hd (E s) N le_rfl = 0 then F (E s) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      change (if walkPositionAt hd s N le_rfl = 0 then F (fun i => s (e i)) else 0) =
        if walkPositionAt hd (fun i => s (e i)) N le_rfl = 0 then F (fun i => s (e i)) else 0
      rw [walk_endpoint_reindex hd s e]
    _ = _ := he

/-- All distinct increments have the same pair sum under the returning-walk event. -/
theorem sum_return_bridge_dot_pair_eq {d N : ℕ} (hd : 0 < d)
    (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) :
    (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0 then realStepDot (s i) (s j) else 0) =
      ∑ s : WalkSteps d N,
        if walkPositionAt hd s N le_rfl = 0 then realStepDot (s i) (s k) else 0 := by
  have h := sum_return_bridge_reindex hd (Equiv.swap j k)
    (fun s : WalkSteps d N => realStepDot (s i) (s j))
  simpa only [Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_left] using h.symm

/-- A returning path has zero inner product of any one step with its total displacement. -/
theorem sum_step_dot_of_return {d N : ℕ} (hd : 0 < d) (s : WalkSteps d N)
    (hs : walkPositionAt hd s N le_rfl = 0) (i : Fin N) :
    (∑ j : Fin N, realStepDot (s i) (s j)) = 0 := by
  have hcoord (r : Fin d) : (∑ j : Fin N, (stepDisplacement (s j) r : ℝ)) = 0 := by
    have h := congrFun hs r
    rw [walkPositionAt_endpoint_sum] at h
    simp only [Finset.sum_apply, Pi.zero_apply] at h
    exact_mod_cast h
  unfold realStepDot
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hcoord, mul_zero, Finset.sum_const_zero]

/-- Exact off-diagonal bridge correlation before normalization.
No positivity or nonempty-return assumption is hidden in this identity. -/
theorem sum_return_bridge_dot_exact {d N : ℕ} (hd : 0 < d) (hN : 2 ≤ N)
    (i j : Fin N) (hij : i ≠ j) :
    (∑ s : WalkSteps d N,
      if walkPositionAt hd s N le_rfl = 0 then realStepDot (s i) (s j) else 0) =
      -(∑ s : WalkSteps d N,
          if walkPositionAt hd s N le_rfl = 0 then (1 : ℝ) else 0) / ((N : ℝ) - 1) := by
  let C : ℝ := ∑ s : WalkSteps d N,
    if walkPositionAt hd s N le_rfl = 0 then realStepDot (s i) (s j) else 0
  let R : ℝ := ∑ s : WalkSteps d N,
    if walkPositionAt hd s N le_rfl = 0 then (1 : ℝ) else 0
  let f (k : Fin N) : ℝ := ∑ s : WalkSteps d N,
    if walkPositionAt hd s N le_rfl = 0 then realStepDot (s i) (s k) else 0
  have htotal : ∑ k : Fin N, f k = 0 := by
    dsimp only [f]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : walkPositionAt hd s N le_rfl = 0
    · simp only [ite_eq_left hs]
      exact sum_step_dot_of_return hd s hs i
    · simp only [ite_eq_right hs, Finset.sum_const_zero]
  have hdiag : f i = R := by simp only [f, R, realStepDot_self]
  have hoff : ∑ k ∈ Finset.univ.erase i, f k = ((N - 1 : ℕ) : ℝ) * C := by
    calc
      _ = ∑ _k ∈ Finset.univ.erase i, C := by
        apply Finset.sum_congr rfl
        intro k hk
        exact (sum_return_bridge_dot_pair_eq hd i j k hij
          (Finset.mem_erase.mp hk).1.symm).symm
      _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ i)
  rw [hoff, hdiag, htotal, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at he
  change C = -R / ((N : ℝ) - 1)
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  apply (eq_div_iff (sub_pos.mpr hn).ne').mpr
  linarith only [he]
/-- A collision-weighted prefix is the first half of a returning simple walk.
This is an exact finite identity for arbitrary signed real observables. -/
theorem average_collision_prefix_eq_return_bridge {d r : ℕ} (hd : 0 < d)
    (F : WalkSteps d r → ℝ) :
    (∑ s : WalkSteps d r,
      simpleWalkTransitionProbability hd r (walkPositionAt hd s r le_rfl) * F s) /
        (2 * (d : ℝ)) ^ r =
      (∑ w : WalkSteps d (r + r),
        if walkPositionAt hd w (r + r) le_rfl = 0
          then F (fun j => w (Fin.castAdd r j)) else 0) / (2 * (d : ℝ)) ^ (r + r) := by
  let E : WalkSteps d r × WalkSteps d r ≃ WalkSteps d (r + r) := Fin.appendEquiv r r
  have hs : (∑ w : WalkSteps d (r + r),
      if walkPositionAt hd w (r + r) le_rfl = 0
        then F (fun j => w (Fin.castAdd r j)) else 0) =
      ∑ s : WalkSteps d r, ∑ t : WalkSteps d r,
        if walkPositionAt hd s r le_rfl = walkPositionAt hd t r le_rfl then F s else 0 := by
    calc
      _ = ∑ p : WalkSteps d r × WalkSteps d r,
          if walkPositionAt hd (E p) (r + r) le_rfl = 0
            then F (fun j => (E p) (Fin.castAdd r j)) else 0 := (E.sum_comp _).symm
      _ = ∑ s : WalkSteps d r, ∑ t : WalkSteps d r,
          if walkPositionAt hd s r le_rfl + walkPositionAt hd t r le_rfl = 0
            then F s else 0 := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro t _
        change (if walkPositionAt hd (Fin.append s t) (r + r) le_rfl = 0
          then F (fun j => (Fin.append s t) (Fin.castAdd r j)) else 0) = _
        rw [walkPositionAt_append_right hd s t r le_rfl]
        simp only [Fin.append_left]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        rw [← (negateWalk (d := d) (N := r)).sum_comp
          (fun t => if walkPositionAt hd s r le_rfl + walkPositionAt hd t r le_rfl = 0
            then F s else (0 : ℝ))]
        apply Finset.sum_congr rfl
        intro t _
        rw [negateWalk_endpoint]
        simp only [← sub_eq_add_neg, sub_eq_zero]
  rw [hs, pow_add, ← div_div]
  apply congrArg (fun x : ℝ => x / (2 * (d : ℝ)) ^ r)
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  unfold simpleWalkTransitionProbability
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : walkPositionAt hd t r le_rfl = walkPositionAt hd s r le_rfl
  · rw [ite_eq_left h, ite_eq_left h.symm, one_mul]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_mul]

/-- The returning mass at twice the horizon is the actual collision probability. -/
theorem average_return_bridge_eq_collision {d r : ℕ} (hd : 0 < d) :
    (∑ w : WalkSteps d (r + r),
      if walkPositionAt hd w (r + r) le_rfl = 0 then (1 : ℝ) else 0) /
        (2 * (d : ℝ)) ^ (r + r) = walkCollisionProbability hd r := by
  change simpleWalkTransitionProbability hd (r + r) 0 = _
  rw [simpleWalkTransitionProbability_eq_coeff, ← two_mul r,
    ← walkCollisionProbability_eq_return_coeff]

/-- The exact pair correlation for two identical simple walks conditioned to meet.
The normalization is the actual positive collision probability. -/
theorem average_collision_step_dot_exact {d r : ℕ} (hd : 0 < d)
    (i j : Fin r) (hij : i ≠ j) :
    (∑ s : WalkSteps d r,
      (simpleWalkTransitionProbability hd r (walkPositionAt hd s r le_rfl) /
        walkCollisionProbability hd r) * realStepDot (s i) (s j)) /
        (2 * (d : ℝ)) ^ r = -1 / (((r + r : ℕ) : ℝ) - 1) := by
  have hR := average_return_bridge_eq_collision (r := r) hd
  have hD := sum_return_bridge_dot_exact hd (by have hi := i.isLt; omega : 2 ≤ r + r)
    (Fin.castAdd r i) (Fin.castAdd r j)
    (by
      intro h
      apply hij
      apply Fin.ext
      exact congrArg (fun x : Fin (r + r) => x.val) h)
  have hC := average_collision_prefix_eq_return_bridge hd
    (fun s : WalkSteps d r => realStepDot (s i) (s j))
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, div_right_comm, hC]
  change ((∑ w : WalkSteps d (r + r),
      if walkPositionAt hd w (r + r) le_rfl = 0
        then realStepDot (w (Fin.castAdd r i)) (w (Fin.castAdd r j)) else 0) /
      (2 * (d : ℝ)) ^ (r + r)) / walkCollisionProbability hd r = _
  rw [hD]
  let R : ℝ := ∑ w : WalkSteps d (r + r),
    if walkPositionAt hd w (r + r) le_rfl = 0 then (1 : ℝ) else 0
  change R / (2 * (d : ℝ)) ^ (r + r) = walkCollisionProbability hd r at hR
  change ((-R / (((r + r : ℕ) : ℝ) - 1)) /
    (2 * (d : ℝ)) ^ (r + r)) / walkCollisionProbability hd r = _
  calc
    _ = -(R / (2 * (d : ℝ)) ^ (r + r)) /
        (((r + r : ℕ) : ℝ) - 1) / walkCollisionProbability hd r := by ring
    _ = _ := by
      rw [hR]
      have hq := (walkCollisionProbability_pos hd r).ne'
      field_simp
/-- A single selected meeting contributes the transition from the declared base. -/
theorem tilted_mass_singleton {d N : ℕ} (hd : 0 < d) (a : Fin (N + 1))
    (k : ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ j ∈ ({k} : Finset ↥(Finset.Icc (1 : ℕ) N)), a.val < j.val)
    (s : WalkSteps d N) :
    walkPinningTiltedWalkMass hd a {k} hA s =
      (simpleWalkTransitionProbability hd (k.val - a.val)
        (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
          walkPositionAt hd s a.val (Nat.le_of_lt_succ a.isLt)) /
        walkCollisionProbability hd (k.val - a.val)) / (2 * (d : ℝ)) ^ N := by
  have hp0 : (walkPinningPreviousMarkedTime {k} k).val = 0 := by
    change (walkPinningPreviousMarkedTime (insert k ∅) k).val = 0
    rw [walkPinningPreviousMarkedTime_insert_of_le ∅ k k le_rfl]
    exact walkPinningPreviousMarkedTime_empty k
  have hp : max a (walkPinningPreviousMarkedTime {k} k) = a := by
    apply Fin.ext
    simp only [Fin.val_max, hp0, max_zero]
  have hpos : walkPositionAt hd s (max a (walkPinningPreviousMarkedTime {k} k)).val
      (Nat.le_of_lt_succ (max a (walkPinningPreviousMarkedTime {k} k)).isLt) =
      walkPositionAt hd s a.val (Nat.le_of_lt_succ a.isLt) :=
    walkPositionAt_congr_time hd s _ _ (congrArg Fin.val hp)
  unfold walkPinningTiltedWalkMass
  dsimp only
  rw [Finset.prod_singleton, hpos]
  simp only [hp]

/-- The actual approved expectation has the exact one-interval pair correlation. -/
theorem tilted_expectation_one_interval_step_dot {d r : ℕ} (hd : 0 < d) (hr : 0 < r)
    (i j : Fin r) (hij : i ≠ j) :
    let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
    walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A
        (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)
        (fun s => realStepDot (s i) (s j)) = -1 / (((r + r : ℕ) : ℝ) - 1) := by
  dsimp only
  unfold walkPinningTiltedExpectation
  simp_rw [tilted_mass_singleton]
  simp only [Fin.val_zero, Nat.sub_zero, walkPositionAt_zero_time, sub_zero]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  simpa only [div_mul_eq_mul_div] using average_collision_step_dot_exact hd i j hij
/-- The same exact correlation stated at the manuscript's physical times 1,...,r. -/
theorem tilted_expectation_one_interval_increment_dot {d r : ℕ}
    (hd : 0 < d) (hr : 0 < r)
    (i j : ↥(Finset.Icc (1 : ℕ) r)) (hij : i ≠ j) :
    let A : Finset ↥(Finset.Icc (1 : ℕ) r) := {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
    walkPinningTiltedExpectation hd (0 : Fin (r + 1)) A
      (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)
      (fun s => ∑ c : Fin d,
        ((walkPositionAt hd s i.val (Finset.mem_Icc.mp i.property).2 c -
          walkPositionAt hd s (i.val - 1)
            ((Nat.sub_le i.val 1).trans (Finset.mem_Icc.mp i.property).2) c : ℤ) : ℝ) *
        ((walkPositionAt hd s j.val (Finset.mem_Icc.mp j.property).2 c -
          walkPositionAt hd s (j.val - 1)
            ((Nat.sub_le j.val 1).trans (Finset.mem_Icc.mp j.property).2) c : ℤ) : ℝ)) =
      -1 / (((r + r : ℕ) : ℝ) - 1) := by
  have hi := Finset.mem_Icc.mp i.property
  have hj := Finset.mem_Icc.mp j.property
  let ii : Fin r := ⟨i.val - 1, by omega⟩
  let jj : Fin r := ⟨j.val - 1, by omega⟩
  have hne : ii ≠ jj := by
    intro h
    apply hij
    apply Subtype.ext
    have he := congrArg Fin.val h
    change i.val - 1 = j.val - 1 at he
    omega
  have he := tilted_expectation_one_interval_step_dot hd hr ii jj hne
  dsimp only at he ⊢
  calc
    _ = walkPinningTiltedExpectation hd (0 : Fin (r + 1))
        {⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩⟩}
        (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)
        (fun s => realStepDot (s ii) (s jj)) := by
      apply congrArg (walkPinningTiltedExpectation hd (0 : Fin (r + 1)) _ _)
      funext s
      unfold realStepDot
      apply Finset.sum_congr rfl
      intro c _
      rw [walkPositionAt_increment hd s (by omega : 0 < i.val),
        walkPositionAt_increment hd s (by omega : 0 < j.val)]
    _ = _ := he
/-- The complete finite conditional-renewal denominator is positive, including equal endpoints. -/
theorem conditional_renewal_normalizing_sum_pos {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) (a b : Fin (N + 1)) (hab : a ≤ b) :
    let patterns := {A : Finset ↥(Finset.Icc (1 : ℕ) N) //
      (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
        max a.val (A.sup (fun k => k.val)) = b.val}
    let weight (A : patterns) : ℝ :=
      ∏ k ∈ A.val, walkCollisionProbability hd
          (k.val - max a.val (walkPinningPreviousMarkedTime A.val k).val) /
        (walkCollisionGreenFunction hd).toReal
    0 < ∑ A : patterns, weight A := by
  dsimp only
  have hex : ∃ A : Finset ↥(Finset.Icc (1 : ℕ) N),
      (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
        max a.val (A.sup (fun k => k.val)) = b.val := by
    by_cases he : a = b
    · refine ⟨∅, ?_, ?_⟩
      · intro k hk
        exact False.elim (Finset.notMem_empty k hk)
      · simp only [Finset.sup_empty, bot_eq_zero, max_zero]
        exact congrArg Fin.val he
    · have hlt : a.val < b.val := lt_of_le_of_ne hab (fun h => he (Fin.ext h))
      let k : ↥(Finset.Icc (1 : ℕ) N) :=
        ⟨b.val, Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_lt_succ b.isLt⟩⟩
      refine ⟨{k}, ?_, ?_⟩
      · intro j hj
        have hjk := Finset.mem_singleton.mp hj
        subst j
        exact ⟨hlt, le_rfl⟩
      · rw [Finset.sup_singleton]
        exact max_eq_right hab
  obtain ⟨A, hA⟩ := hex
  let patterns := {A : Finset ↥(Finset.Icc (1 : ℕ) N) //
    (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
      max a.val (A.sup (fun k => k.val)) = b.val}
  let : Nonempty patterns := ⟨⟨A, hA⟩⟩
  apply Finset.sum_pos
  · intro A _
    apply Finset.prod_pos
    intro k _
    exact div_pos (walkCollisionProbability_pos hd _)
      (walkCollisionGreenFunction_toReal_pos hd hd3)
  · exact Finset.univ_nonempty


/-- Constants have their usual expectation under the actual conditional renewal law. -/
theorem conditional_renewal_expectation_const {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (a b : Fin (N + 1)) (hab : a ≤ b) (c : ℝ) :
    walkPinningConditionalRenewalExpectation hd hd3 a b hab (fun _ _ => c) = c := by
  unfold walkPinningConditionalRenewalExpectation
  dsimp only
  rw [← Finset.sum_mul]
  exact mul_div_cancel_left₀ c (conditional_renewal_normalizing_sum_pos hd hd3 a b hab).ne'

/-- Addition is preserved by the actual finite conditional renewal expectation. -/
theorem conditional_renewal_expectation_add {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (a b : Fin (N + 1)) (hab : a ≤ b)
    (F G : (A : Finset ↥(Finset.Icc (1 : ℕ) N)) → (∀ k ∈ A, a.val < k.val) → ℝ) :
    walkPinningConditionalRenewalExpectation hd hd3 a b hab (fun A hA => F A hA + G A hA) =
      walkPinningConditionalRenewalExpectation hd hd3 a b hab F +
        walkPinningConditionalRenewalExpectation hd hd3 a b hab G := by
  unfold walkPinningConditionalRenewalExpectation
  dsimp only
  simp only [mul_add, Finset.sum_add_distrib, add_div]

/-- Subtraction is preserved by the actual finite conditional renewal expectation. -/
theorem conditional_renewal_expectation_sub {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (a b : Fin (N + 1)) (hab : a ≤ b)
    (F G : (A : Finset ↥(Finset.Icc (1 : ℕ) N)) → (∀ k ∈ A, a.val < k.val) → ℝ) :
    walkPinningConditionalRenewalExpectation hd hd3 a b hab (fun A hA => F A hA - G A hA) =
      walkPinningConditionalRenewalExpectation hd hd3 a b hab F -
        walkPinningConditionalRenewalExpectation hd hd3 a b hab G := by
  unfold walkPinningConditionalRenewalExpectation
  dsimp only
  simp only [mul_sub, Finset.sum_sub_distrib, sub_div]

/-- A real scalar can be taken outside conditional renewal expectation. -/
theorem conditional_renewal_expectation_mul_const {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (a b : Fin (N + 1)) (hab : a ≤ b)
    (F : (A : Finset ↥(Finset.Icc (1 : ℕ) N)) → (∀ k ∈ A, a.val < k.val) → ℝ) (c : ℝ) :
    walkPinningConditionalRenewalExpectation hd hd3 a b hab (fun A hA => F A hA * c) =
      walkPinningConditionalRenewalExpectation hd hd3 a b hab F * c := by
  unfold walkPinningConditionalRenewalExpectation
  dsimp only
  simp only [← mul_assoc, ← Finset.sum_mul, div_mul_eq_mul_div]

/-- Nonnegative observables have nonnegative conditional renewal expectation. -/
theorem conditional_renewal_expectation_nonneg {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (a b : Fin (N + 1)) (hab : a ≤ b)
    (F : (A : Finset ↥(Finset.Icc (1 : ℕ) N)) → (∀ k ∈ A, a.val < k.val) → ℝ)
    (hF : ∀ A hA, 0 ≤ F A hA) :
    0 ≤ walkPinningConditionalRenewalExpectation hd hd3 a b hab F := by
  unfold walkPinningConditionalRenewalExpectation
  dsimp only
  apply div_nonneg _ (conditional_renewal_normalizing_sum_pos hd hd3 a b hab).le
  apply Finset.sum_nonneg
  intro A _
  apply mul_nonneg _ (hF _ _)
  apply Finset.prod_nonneg
  intro k _
  exact div_nonneg (walkCollisionProbability_pos hd _).le
    (walkCollisionGreenFunction_toReal_pos hd hd3).le

/-- Pointwise comparison is preserved by the actual conditional renewal expectation. -/
theorem conditional_renewal_expectation_mono {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (a b : Fin (N + 1)) (hab : a ≤ b)
    (F G : (A : Finset ↥(Finset.Icc (1 : ℕ) N)) → (∀ k ∈ A, a.val < k.val) → ℝ)
    (hFG : ∀ A hA, F A hA ≤ G A hA) :
    walkPinningConditionalRenewalExpectation hd hd3 a b hab F ≤
      walkPinningConditionalRenewalExpectation hd hd3 a b hab G := by
  unfold walkPinningConditionalRenewalExpectation
  dsimp only
  apply div_le_div_of_nonneg_right _ (conditional_renewal_normalizing_sum_pos hd hd3 a b hab).le
  apply Finset.sum_le_sum
  intro A _
  apply mul_le_mul_of_nonneg_left (hFG _ _)
  apply Finset.prod_nonneg
  intro k _
  exact div_nonneg (walkCollisionProbability_pos hd _).le
    (walkCollisionGreenFunction_toReal_pos hd hd3).le

/-- The arbitrary-center second moment has the usual expansion under the actual renewal law. -/
theorem conditional_renewal_expectation_square_sub {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (a b : Fin (N + 1)) (hab : a ≤ b)
    (F : (A : Finset ↥(Finset.Icc (1 : ℕ) N)) → (∀ k ∈ A, a.val < k.val) → ℝ) (c : ℝ) :
    walkPinningConditionalRenewalExpectation hd hd3 a b hab (fun A hA => (F A hA - c) ^ 2) =
      walkPinningConditionalRenewalExpectation hd hd3 a b hab (fun A hA => F A hA ^ 2) -
        2 * walkPinningConditionalRenewalExpectation hd hd3 a b hab F * c + c ^ 2 := by
  have hp (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (hA : ∀ k ∈ A, a.val < k.val) :
      (F A hA - c) ^ 2 = F A hA ^ 2 - F A hA * (2 * c) + c ^ 2 := by ring
  simp_rw [hp]
  rw [conditional_renewal_expectation_add, conditional_renewal_expectation_sub,
    conditional_renewal_expectation_mul_const, conditional_renewal_expectation_const]
  ring

/-- The centered second moment is the second moment minus the square of its actual mean. -/
theorem conditional_renewal_expectation_centered_square {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (a b : Fin (N + 1)) (hab : a ≤ b)
    (F : (A : Finset ↥(Finset.Icc (1 : ℕ) N)) → (∀ k ∈ A, a.val < k.val) → ℝ) :
    walkPinningConditionalRenewalExpectation hd hd3 a b hab
        (fun A hA => (F A hA - walkPinningConditionalRenewalExpectation hd hd3 a b hab F) ^ 2) =
      walkPinningConditionalRenewalExpectation hd hd3 a b hab (fun A hA => F A hA ^ 2) -
        (walkPinningConditionalRenewalExpectation hd hd3 a b hab F) ^ 2 := by
  rw [conditional_renewal_expectation_square_sub]
  ring

/-- A cutoff is controlled by the actual mean event and centered second moment.
The separate mean threshold may grow with the block length while the cutoff stays fixed. -/
theorem tilted_cutoff_le_mean_event_variance {d N : ℕ} (hd : 0 < d)
    (a : Fin (N + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (F : WalkSteps d N → ℝ)
    {ε K T : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hKT : K < T) :
    let μ := walkPinningTiltedExpectation hd a A hA F
    walkPinningTiltedExpectation hd a A hA (fun s => if K < F s then ε else 1) ≤
      ε + (if μ ≤ T then 1 else 0) +
        walkPinningTiltedExpectation hd a A hA (fun s => (F s - μ) ^ 2) / (T - K) ^ 2 := by
  dsimp only
  let μ := walkPinningTiltedExpectation hd a A hA F
  let V := walkPinningTiltedExpectation hd a A hA (fun s => (F s - μ) ^ 2)
  have hV : 0 ≤ V := tilted_expectation_nonneg hd a A hA _ (fun s => sq_nonneg _)
  by_cases hbad : μ ≤ T
  · have hone : walkPinningTiltedExpectation hd a A hA
        (fun s => if K < F s then ε else 1) ≤ 1 := by
      calc
        _ ≤ walkPinningTiltedExpectation hd a A hA (fun _ => 1) :=
          tilted_expectation_mono hd a A hA _ _ (fun s => by
            split_ifs
            · exact hε1
            · exact le_refl 1)
        _ = 1 := tilted_expectation_const hd a A hA 1
    change _ ≤ ε + (if μ ≤ T then 1 else 0) + V / (T - K) ^ 2
    rw [ite_eq_left hbad]
    have hvK := div_nonneg hV (sq_nonneg (T - K))
    linarith only [hone, hε0, hvK]
  · have hmean : T < μ := lt_of_not_ge hbad
    have hKμ : K < μ := hKT.trans hmean
    have hden : (T - K) ^ 2 ≤ (μ - K) ^ 2 :=
      pow_le_pow_left₀ (sub_pos.mpr hKT).le (sub_le_sub_right hmean.le K) 2
    have hquot : V / (μ - K) ^ 2 ≤ V / (T - K) ^ 2 :=
      div_le_div_of_nonneg_left hV (sq_pos_of_pos (sub_pos.mpr hKT)) hden
    change _ ≤ ε + (if μ ≤ T then 1 else 0) + V / (T - K) ^ 2
    rw [ite_eq_right hbad, add_zero]
    exact (tilted_expectation_cutoff_bound hd a A hA F hε0 hKμ).trans
      (add_le_add (le_refl ε) hquot)

/-- Averaging the actual conditional cutoff bound produces the source's mean/variance split. -/
theorem conditional_tilted_cutoff_le_mean_event_variance {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (a b : Fin (N + 1)) (hab : a ≤ b)
    (F : WalkSteps d N → ℝ) {ε K T : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hKT : K < T) :
    walkPinningConditionalRenewalExpectation hd hd3 a b hab
        (fun A hA => walkPinningTiltedExpectation hd a A hA
          (fun s => if K < F s then ε else 1)) ≤
      ε + walkPinningConditionalRenewalExpectation hd hd3 a b hab
        (fun A hA => if walkPinningTiltedExpectation hd a A hA F ≤ T then 1 else 0) +
      walkPinningConditionalRenewalExpectation hd hd3 a b hab
        (fun A hA => walkPinningTiltedExpectation hd a A hA
          (fun s => (F s - walkPinningTiltedExpectation hd a A hA F) ^ 2)) / (T - K) ^ 2 := by
  let V (A : Finset ↥(Finset.Icc (1 : ℕ) N)) (hA : ∀ k ∈ A, a.val < k.val) :=
    walkPinningTiltedExpectation hd a A hA
      (fun s => (F s - walkPinningTiltedExpectation hd a A hA F) ^ 2)
  have hdiv : walkPinningConditionalRenewalExpectation hd hd3 a b hab
      (fun A hA => V A hA / (T - K) ^ 2) =
      walkPinningConditionalRenewalExpectation hd hd3 a b hab V / (T - K) ^ 2 := by
    simpa only [div_eq_mul_inv] using
      conditional_renewal_expectation_mul_const hd hd3 a b hab V ((T - K) ^ 2)⁻¹
  calc
    _ ≤ walkPinningConditionalRenewalExpectation hd hd3 a b hab
        (fun A hA => ε +
          (if walkPinningTiltedExpectation hd a A hA F ≤ T then 1 else 0) + V A hA / (T - K) ^ 2) :=
      conditional_renewal_expectation_mono hd hd3 a b hab _ _
        (fun A hA => tilted_cutoff_le_mean_event_variance hd a A hA F hε0 hε1 hKT)
    _ = _ := by
      rw [conditional_renewal_expectation_add, conditional_renewal_expectation_add,
        conditional_renewal_expectation_const, hdiv]

/-- The literal one-block product is exactly the source's single-block cutoff function. -/
theorem change_weight_singleton_first_block {d : ℕ} (hd : 0 < d)
    (L : ℕ+) (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (s : WalkSteps d L.val)
    (hI : ∀ k ∈ ({1} : Finset ℕ+), k.val * L.val ≤ L.val) :
    walkPinningChangeWeight hd L K γ hγ hγ1 s {1} hI =
      if K < walkPinningBlockQuadraticForm hd L s 1 (by simp)
        then walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1 := by
  unfold walkPinningChangeWeight
  let k0 : ↥({1} : Finset ℕ+) := ⟨1, Finset.mem_singleton_self 1⟩
  have he (k : ↥({1} : Finset ℕ+)) : k = k0 :=
    Subtype.ext (Finset.mem_singleton.mp k.property)
  calc
    _ = ∏ _k : ↥({1} : Finset ℕ+),
        if K < walkPinningBlockQuadraticForm hd L s 1 (by simp)
          then walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1 := by
      apply Finset.prod_congr rfl
      intro k _
      rw [he k]
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_singleton, pow_one]

/-- The source's actual first-block change weight satisfies the normalized mean/variance split. -/
theorem conditional_change_weight_le_mean_event_variance {d : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (L : ℕ+) (a b : Fin (L.val + 1)) (hab : a ≤ b)
    (K γ T : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (hKT : K < T)
    (hI : ∀ k ∈ ({1} : Finset ℕ+), k.val * L.val ≤ L.val) :
    let F : WalkSteps d L.val → ℝ := fun s => walkPinningBlockQuadraticForm hd L s 1 (by simp)
    walkPinningConditionalRenewalExpectation hd hd3 a b hab
        (fun A hA => walkPinningTiltedExpectation hd a A hA
          (fun s => walkPinningChangeWeight hd L K γ hγ hγ1 s {1} hI)) ≤
      walkPinningChangeEpsilon hd L K γ hγ hγ1 +
        walkPinningConditionalRenewalExpectation hd hd3 a b hab
          (fun A hA => if walkPinningTiltedExpectation hd a A hA F ≤ T then 1 else 0) +
        walkPinningConditionalRenewalExpectation hd hd3 a b hab
          (fun A hA => walkPinningTiltedExpectation hd a A hA
            (fun s => (F s - walkPinningTiltedExpectation hd a A hA F) ^ 2)) / (T - K) ^ 2 := by
  dsimp only
  simp_rw [change_weight_singleton_first_block hd L K γ hγ hγ1]
  exact conditional_tilted_cutoff_le_mean_event_variance hd hd3 a b hab _
    (walkPinningChangeEpsilon_nonneg hd L K γ hγ hγ1)
    (walkPinningChangeEpsilon_le_one hd L K γ hγ hγ1) hKT

end
end LeanPractice.PathOverlap.Providers
