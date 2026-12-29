module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TransitionProbability
public import LeanPractice.PathOverlap.Frozen.WalkPinning.ConstrainedPartitionFunction
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalKernel
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalWeight
public import LeanPractice.PathOverlap.WalkPinningDefinitions
public import LeanPractice.PathOverlap.Internal.FiniteWalkKernels
import LeanPractice.PathOverlap.Internal.FinitePartition
import LeanPractice.PathOverlap.Internal.FinitePartitionMaxima
import Drafts.PathOverlap.Frozen.WalkCollisionGreenFunctionSpec
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import LeanPractice.PathOverlap.Internal.PathConcatenation
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic

open scoped BigOperators Classical ENNReal
namespace LeanPractice.PathOverlap.Internal
public section


/-- The approved probability formula is the coefficient of the existing walk kernel. -/
theorem simpleWalkTransitionProbability_eq_coeff {d : ℕ} (hd : 0 < d)
    (N : ℕ) (x : LatticeSite d) :
    simpleWalkTransitionProbability hd N x = (simpleWalkKernel hd ^ N).coeff x :=
  (simpleWalkKernel_coeff hd N x).symm

theorem simpleWalkTransitionProbability_nonneg {d : ℕ} (hd : 0 < d)
    (N : ℕ) (x : LatticeSite d) : 0 ≤ simpleWalkTransitionProbability hd N x := by
  rw [simpleWalkTransitionProbability_eq_coeff]
  exact finiteKernel_pow_nonneg (simpleWalkKernel hd) (simpleWalkKernel_nonneg hd) N x

@[simp] theorem simpleWalkTransitionProbability_zero {d : ℕ} (hd : 0 < d)
    (x : LatticeSite d) :
    simpleWalkTransitionProbability hd 0 x = if x = 0 then (1 : ℝ) else 0 := by
  rw [simpleWalkTransitionProbability_eq_coeff, pow_zero]
  simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, eq_comm]

@[simp] theorem walkCollisionProbability_zero {d : ℕ} (hd : 0 < d) :
    walkCollisionProbability hd 0 = 1 := by
  rw [walkCollisionProbability_eq_return_coeff, Nat.mul_zero, pow_zero]
  simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, ite_true]

theorem walkCollisionProbability_summable {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) :
    Summable (fun n : ℕ+ => walkCollisionProbability hd n) := by
  have hf : (∑' n : ℕ+, ENNReal.ofReal (walkCollisionProbability hd n)) ≠ ⊤ :=
    ((LeanPractice.PathOverlap.walkCollisionGreenFunction_spec d hd).2 hd3).ne
  have hs := ENNReal.summable_toReal hf
  have heq : (fun n : ℕ+ => (ENNReal.ofReal (walkCollisionProbability hd n)).toReal) =
      (fun n : ℕ+ => walkCollisionProbability hd n) := by
    funext n
    exact ENNReal.toReal_ofReal (walkCollisionProbability_pos hd n).le
  rw [heq] at hs
  exact hs

theorem hasSum_walkCollisionProbability {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) :
    HasSum (fun n : ℕ+ => walkCollisionProbability hd n)
      (walkCollisionGreenFunction hd).toReal := by
  have hs := (walkCollisionProbability_summable hd hd3).hasSum
  have heq : (walkCollisionGreenFunction hd).toReal =
      ∑' n : ℕ+, walkCollisionProbability hd n := by
    unfold walkCollisionGreenFunction
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro n
    exact ENNReal.toReal_ofReal (walkCollisionProbability_pos hd n).le
  rw [heq]
  exact hs

theorem tsum_walkCollisionProbability {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) :
    (∑' n : ℕ+, walkCollisionProbability hd n) =
      (walkCollisionGreenFunction hd).toReal :=
  (hasSum_walkCollisionProbability hd hd3).tsum_eq

theorem walkPinningRenewalKernel_pos {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (n : ℕ+) : 0 < walkPinningRenewalKernel hd hd3 n :=
  div_pos (walkCollisionProbability_pos hd n) (walkCollisionGreenFunction_toReal_pos hd hd3)

theorem walkPinningRenewalKernel_summable {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) :
    Summable (walkPinningRenewalKernel hd hd3) :=
  (walkCollisionProbability_summable hd hd3).div_const _

/-- The approved sequence really has total mass one on strictly positive gaps. -/
theorem tsum_walkPinningRenewalKernel {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) :
    (∑' n : ℕ+, walkPinningRenewalKernel hd hd3 n) = 1 := by
  unfold walkPinningRenewalKernel
  rw [tsum_div_const, tsum_walkCollisionProbability hd hd3,
    div_self (walkCollisionGreenFunction_toReal_pos hd hd3).ne']

theorem walkPinningRenewalKernel_le_one {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (n : ℕ+) : walkPinningRenewalKernel hd hd3 n ≤ 1 := by
  rw [← tsum_walkPinningRenewalKernel hd hd3]
  exact (walkPinningRenewalKernel_summable hd hd3).le_tsum n
    (fun m _ => (walkPinningRenewalKernel_pos hd hd3 m).le)

theorem walkPinningRenewalWeight_nonneg {d : ℕ} (hd : 0 < d) {z : ℝ}
    (hz : 0 ≤ z) (N : ℕ) (x : LatticeSite d) :
    0 ≤ walkPinningRenewalWeight hd z N x :=
  div_nonneg (mul_nonneg hz (simpleWalkTransitionProbability_nonneg hd N x))
    (walkCollisionProbability_pos hd N).le

@[simp] theorem walkPinningRenewalWeight_zero_parameter {d : ℕ} (hd : 0 < d)
    (N : ℕ) (x : LatticeSite d) : walkPinningRenewalWeight hd 0 N x = 0 := by
  simp only [walkPinningRenewalWeight, zero_mul, zero_div]

@[simp] theorem walkPinningRenewalWeight_zero_horizon {d : ℕ} (hd : 0 < d)
    (z : ℝ) (x : LatticeSite d) :
    walkPinningRenewalWeight hd z 0 x = if x = 0 then z else 0 := by
  simp only [walkPinningRenewalWeight, simpleWalkTransitionProbability_zero,
    walkCollisionProbability_zero, div_one]
  split_ifs <;> simp only [mul_one, mul_zero]

theorem walkPinningRenewalWeight_mono_parameter {d : ℕ} (hd : 0 < d)
    {z w : ℝ} (hzw : z ≤ w) (N : ℕ) (x : LatticeSite d) :
    walkPinningRenewalWeight hd z N x ≤ walkPinningRenewalWeight hd w N x := by
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hzw
    (simpleWalkTransitionProbability_nonneg hd N x)) (walkCollisionProbability_pos hd N).le

theorem walkPinningRenewalKernel_mul_weight {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (z : ℝ) (n : ℕ+) (x : LatticeSite d) :
    walkPinningRenewalKernel hd hd3 n * walkPinningRenewalWeight hd z n x =
      z * simpleWalkTransitionProbability hd n x / (walkCollisionGreenFunction hd).toReal := by
  unfold walkPinningRenewalKernel walkPinningRenewalWeight
  have hq := (walkCollisionProbability_pos hd n).ne'
  field_simp

theorem walkPinningRenewalKernel_mul_rescaled_weight {d : ℕ} (hd : 0 < d)
    (hd3 : 3 ≤ d) (h : ℝ) (n : ℕ+) (x : LatticeSite d) :
    walkPinningRenewalKernel hd hd3 n *
      walkPinningRenewalWeight hd
        ((Real.exp h - 1) * (walkCollisionGreenFunction hd).toReal) n x =
      (Real.exp h - 1) * simpleWalkTransitionProbability hd n x := by
  rw [walkPinningRenewalKernel_mul_weight]
  have hG := (walkCollisionGreenFunction_toReal_pos hd hd3).ne'
  field_simp

theorem walkPinning_critical_rescaled_parameter {d : ℕ} (hd : 0 < d)
    (hd3 : 3 ≤ d) :
    (Real.exp (Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹)) - 1) *
      (walkCollisionGreenFunction hd).toReal = 1 := by
  have hG := walkCollisionGreenFunction_toReal_pos hd hd3
  rw [Real.exp_log (by positivity : 0 < 1 + (walkCollisionGreenFunction hd).toReal⁻¹)]
  field_simp
  ring

/-- The fixed path itself supplies a positive constrained term for every real reward. -/
theorem walkPinningConstrainedPartitionFunction_pos {d N : ℕ} (hd : 0 < d)
    (h : ℝ) (s : WalkSteps d N) : 0 < walkPinningConstrainedPartitionFunction hd h s := by
  apply div_pos _ (pow_pos (by positivity) _)
  have hterm := Finset.single_le_sum
    (s := (Finset.univ : Finset (WalkSteps d N)))
    (f := fun t => if walkPositionAt hd s N le_rfl = walkPositionAt hd t N le_rfl
      then Real.exp (h * (walkCollisionCount hd s t : ℝ)) else 0)
    (fun t _ => by split_ifs <;> positivity) (Finset.mem_univ s)
  simp only [ite_true] at hterm
  exact (Real.exp_pos _).trans_le hterm

theorem walkPinningConstrainedPartitionFunction_le_free {d N : ℕ} (hd : 0 < d)
    (h : ℝ) (s : WalkSteps d N) :
    walkPinningConstrainedPartitionFunction hd h s ≤ walkPinningPartitionFunction hd h s := by
  apply div_le_div_of_nonneg_right _ (pow_nonneg (by positivity) _)
  apply Finset.sum_le_sum
  intro t _
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

@[simp] theorem walkPinningConstrainedPartitionFunction_zero_horizon {d : ℕ}
    (hd : 0 < d) (h : ℝ) (s : WalkSteps d 0) :
    walkPinningConstrainedPartitionFunction hd h s = 1 := by
  unfold walkPinningConstrainedPartitionFunction
  rw [pow_zero, div_one]
  calc
    _ = ∑ _t : WalkSteps d 0, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro t _
      have hz := (walkPositionAt_time_zero hd s).trans (walkPositionAt_time_zero hd t).symm
      rw [ite_eq_left hz, walkCollisionCount_zero]
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero]
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        card_walkSteps, pow_zero]

@[simp] theorem walkPinningConstrainedPartitionFunction_zero_reward {d N : ℕ}
    (hd : 0 < d) (s : WalkSteps d N) :
    walkPinningConstrainedPartitionFunction hd 0 s =
      simpleWalkTransitionProbability hd N (walkPositionAt hd s N le_rfl) := by
  simp only [walkPinningConstrainedPartitionFunction, simpleWalkTransitionProbability,
    zero_mul, Real.exp_zero, eq_comm]

theorem walkPinningConstrainedPartitionFunction_mono_reward {d N : ℕ}
    (hd : 0 < d) (s : WalkSteps d N) {h k : ℝ} (hhk : h ≤ k) :
    walkPinningConstrainedPartitionFunction hd h s ≤
      walkPinningConstrainedPartitionFunction hd k s := by
  apply div_le_div_of_nonneg_right _ (pow_nonneg (by positivity) _)
  apply Finset.sum_le_sum
  intro t _
  split_ifs
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hhk (Nat.cast_nonneg _))
  · exact le_rfl


/-- Independence of a future walk segment after fixing the earlier endpoint.
The earlier path can carry arbitrary real weights; no positivity premise is needed. -/
theorem average_walk_endpoint_extension {d M N : ℕ} (hd : 0 < d)
    (F : WalkSteps d M → ℝ) (x y : LatticeSite d) :
    ((∑ u : WalkSteps d (M + N),
      if walkPositionAt hd u M (by omega) = x ∧
          walkPositionAt hd u (M + N) le_rfl = x + y
        then F (fun j => u (Fin.castAdd N j)) else 0) /
      (2 * (d : ℝ)) ^ (M + N)) =
    ((∑ a : WalkSteps d M,
      if walkPositionAt hd a M le_rfl = x then F a else 0) /
        (2 * (d : ℝ)) ^ M) * simpleWalkTransitionProbability hd N y := by
  let e : WalkSteps d M × WalkSteps d N ≃ WalkSteps d (M + N) := Fin.appendEquiv M N
  have hsum : (∑ u : WalkSteps d (M + N),
      if walkPositionAt hd u M (by omega) = x ∧
          walkPositionAt hd u (M + N) le_rfl = x + y
        then F (fun j => u (Fin.castAdd N j)) else 0) =
      (∑ a : WalkSteps d M, if walkPositionAt hd a M le_rfl = x then F a else 0) *
        ∑ b : WalkSteps d N, if walkPositionAt hd b N le_rfl = y then (1 : ℝ) else 0 := by
    calc
      _ = ∑ p : WalkSteps d M × WalkSteps d N,
          if walkPositionAt hd (e p) M (by omega) = x ∧
              walkPositionAt hd (e p) (M + N) le_rfl = x + y
            then F (fun j => (e p) (Fin.castAdd N j)) else 0 := (e.sum_comp _).symm
      _ = ∑ a : WalkSteps d M, ∑ b : WalkSteps d N,
          (if walkPositionAt hd a M le_rfl = x then F a else 0) *
            (if walkPositionAt hd b N le_rfl = y then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        change (if walkPositionAt hd (Fin.append a b) M (by omega) = x ∧
            walkPositionAt hd (Fin.append a b) (M + N) le_rfl = x + y
          then F (fun j => (Fin.append a b) (Fin.castAdd N j)) else 0) = _
        rw [walkPositionAt_append_left hd a b M le_rfl,
          walkPositionAt_append_right hd a b N le_rfl]
        simp only [Fin.append_left]
        by_cases ha : walkPositionAt hd a M le_rfl = x
        · simp only [ha, true_and, add_left_cancel_iff]
          split_ifs <;> simp only [mul_one, mul_zero]
        · simp only [ha, false_and, ite_false, zero_mul]
      _ = _ := by
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
  rw [hsum, simpleWalkTransitionProbability, pow_add]
  exact (div_mul_div_comm _ _ _ _).symm


/-- Restricting increments preserves every earlier physical-time position. -/
theorem walkPositionAt_prefix {d M N : ℕ} (hd : 0 < d) (hMN : M ≤ N)
    (s : WalkSteps d N) (k : ℕ) (hk : k ≤ M) :
    walkPositionAt hd (fun j : Fin M => s (Fin.castLE hMN j)) k hk =
      walkPositionAt hd s k (hk.trans hMN) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hMN
  change walkPositionAt hd (fun j => s (Fin.castAdd l j)) k hk = _
  simpa only [Fin.append_castAdd_natAdd] using
    (walkPositionAt_append_left hd (fun j => s (Fin.castAdd l j))
      (fun j => s (Fin.natAdd M j)) k hk).symm

/-- Averaging a function of an initial path segment does not depend on the free tail. -/
theorem average_walk_prefix {d M N : ℕ} (hd : 0 < d) (F : WalkSteps d M → ℝ) :
    (∑ u : WalkSteps d (M + N), F (fun j => u (Fin.castAdd N j))) /
      (2 * (d : ℝ)) ^ (M + N) =
    (∑ a : WalkSteps d M, F a) / (2 * (d : ℝ)) ^ M := by
  let e : WalkSteps d M × WalkSteps d N ≃ WalkSteps d (M + N) := Fin.appendEquiv M N
  have hs : (∑ u : WalkSteps d (M + N), F (fun j => u (Fin.castAdd N j))) =
      (∑ a : WalkSteps d M, F a) * (2 * (d : ℝ)) ^ N := by
    calc
      _ = ∑ p : WalkSteps d M × WalkSteps d N,
          F (fun j => (e p) (Fin.castAdd N j)) := (e.sum_comp _).symm
      _ = ∑ a : WalkSteps d M, ∑ _b : WalkSteps d N, F a := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        change F (fun j => (Fin.append a b) (Fin.castAdd N j)) = F a
        exact congrArg F (funext (fun j => Fin.append_left a b j))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_walkSteps]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        exact mul_comm _ _
  rw [hs, pow_add]
  have hN : (2 * (d : ℝ)) ^ N ≠ 0 := pow_ne_zero _ (by positivity)
  exact mul_div_mul_right _ _ hN

theorem average_walk_prefix_le {d M N : ℕ} (hd : 0 < d) (hMN : M ≤ N)
    (F : WalkSteps d M → ℝ) :
    (∑ u : WalkSteps d N, F (fun j => u (Fin.castLE hMN j))) /
      (2 * (d : ℝ)) ^ N = (∑ a : WalkSteps d M, F a) / (2 * (d : ℝ)) ^ M := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hMN
  exact average_walk_prefix hd F

/-- The finite prefix product uses actual times 1 through M, including M. -/
theorem exp_walkCollisionCount_prefix_eq_prod {d M N : ℕ} (hd : 0 < d)
    (hMN : M ≤ N) (h : ℝ) (s t : WalkSteps d N) :
    Real.exp (h * (walkCollisionCount hd
      (fun j : Fin M => s (Fin.castLE hMN j))
      (fun j : Fin M => t (Fin.castLE hMN j)) : ℝ)) =
      ∏ k ∈ (Finset.univ : Finset ↥(Finset.Icc (1 : ℕ) N)).filter (fun k => k.val ≤ M),
        if walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
            walkPositionAt hd t k.val (Finset.mem_Icc.mp k.property).2
          then Real.exp h else 1 := by
  rw [exp_walkCollisionCount_eq_prod]
  let f (k : ↥(Finset.Icc (1 : ℕ) M)) : ↥(Finset.Icc (1 : ℕ) N) :=
    ⟨k.val, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp k.property).1,
      (Finset.mem_Icc.mp k.property).2.trans hMN⟩⟩
  apply Finset.prod_bij (fun k _ => f k)
  · intro k _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp k.property).2⟩
  · intro a _ b _ heq
    exact Subtype.ext (congrArg (fun k : ↥(Finset.Icc (1 : ℕ) N) => k.val) heq)
  · intro k hk
    have hkm := (Finset.mem_filter.mp hk).2
    refine ⟨⟨k.val, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp k.property).1, hkm⟩⟩,
      Finset.mem_univ _, ?_⟩
    exact Subtype.ext rfl
  · intro k _
    dsimp only [f]
    rw [walkPositionAt_prefix hd hMN s, walkPositionAt_prefix hd hMN t]


/-- Grouping the binomial expansion by its last selected collision time.
Later unmarked collisions remain allowed. The identity holds for every real reward. -/
theorem exp_walkCollisionCount_eq_last_marked_sum {d N : ℕ} (hd : 0 < d)
    (h : ℝ) (s t : WalkSteps d N) :
    Real.exp (h * (walkCollisionCount hd s t : ℝ)) =
      1 + (1 - Real.exp (-h)) * ∑ k : ↥(Finset.Icc (1 : ℕ) N),
        if walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
            walkPositionAt hd t k.val (Finset.mem_Icc.mp k.property).2
          then Real.exp (h * (walkCollisionCount hd
            (fun j : Fin k.val => s (Fin.castLE (Finset.mem_Icc.mp k.property).2 j))
            (fun j : Fin k.val => t (Fin.castLE (Finset.mem_Icc.mp k.property).2 j)) : ℝ))
          else 0 := by
  let B (k : ↥(Finset.Icc (1 : ℕ) N)) : ℝ := (Real.exp h - 1) *
    (if walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
        walkPositionAt hd t k.val (Finset.mem_Icc.mp k.property).2 then 1 else 0)
  have hlocal (k : ↥(Finset.Icc (1 : ℕ) N)) :
      (if walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
          walkPositionAt hd t k.val (Finset.mem_Icc.mp k.property).2
        then Real.exp h else 1) = 1 + B k := by
    dsimp only [B]
    split_ifs <;> ring
  have hcoef : (1 - Real.exp (-h)) * Real.exp h = Real.exp h - 1 := by
    rw [Real.exp_neg]
    field_simp
  rw [exp_walkCollisionCount_eq_prod]
  calc
    _ = ∏ k : ↥(Finset.Icc (1 : ℕ) N), (1 + B k) :=
      Finset.prod_congr rfl (fun k _ => hlocal k)
    _ = 1 + ∑ k : ↥(Finset.Icc (1 : ℕ) N), B k *
        ∏ j ∈ (Finset.univ : Finset ↥(Finset.Icc (1 : ℕ) N)).filter (fun j => j < k),
          (1 + B j) := Finset.prod_one_add_ordered Finset.univ B
    _ = _ := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
          walkPositionAt hd t k.val (Finset.mem_Icc.mp k.property).2
      · rw [ite_eq_left hk]
        have hset : (Finset.univ : Finset ↥(Finset.Icc (1 : ℕ) N)).filter
            (fun j => j.val ≤ k.val) =
            insert k ((Finset.univ : Finset ↥(Finset.Icc (1 : ℕ) N)).filter (fun j => j < k)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Subtype.ext_iff]
          change j.val ≤ k.val ↔ j.val = k.val ∨ j.val < k.val
          omega
        have hprefix : Real.exp (h * (walkCollisionCount hd
            (fun j : Fin k.val => s (Fin.castLE (Finset.mem_Icc.mp k.property).2 j))
            (fun j : Fin k.val => t (Fin.castLE (Finset.mem_Icc.mp k.property).2 j)) : ℝ)) =
            Real.exp h * ∏ j ∈
              (Finset.univ : Finset ↥(Finset.Icc (1 : ℕ) N)).filter (fun j => j < k),
              (1 + B j) := by
          rw [exp_walkCollisionCount_prefix_eq_prod hd (Finset.mem_Icc.mp k.property).2,
            hset, Finset.prod_insert (by simp), ite_eq_left hk]
          congr 1
          exact Finset.prod_congr rfl (fun j _ => hlocal j)
        rw [hprefix]
        dsimp only [B]
        rw [ite_eq_left hk, mul_one, ← hcoef]
        exact mul_assoc _ _ _
      · dsimp only [B]
        rw [ite_eq_right hk, mul_zero, zero_mul, ite_eq_right hk, mul_zero]


/-- The two-block identity at any earlier physical time, with a prescribed final site. -/
theorem average_walk_endpoint_extension_le {d M N : ℕ} (hd : 0 < d) (hMN : M ≤ N)
    (F : WalkSteps d M → ℝ) (x y : LatticeSite d) :
    ((∑ u : WalkSteps d N,
      if walkPositionAt hd u M hMN = x ∧ walkPositionAt hd u N le_rfl = y
        then F (fun j => u (Fin.castLE hMN j)) else 0) / (2 * (d : ℝ)) ^ N) =
    ((∑ a : WalkSteps d M, if walkPositionAt hd a M le_rfl = x then F a else 0) /
      (2 * (d : ℝ)) ^ M) * simpleWalkTransitionProbability hd (N - M) (y - x) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hMN
  have hxy : x + (y - x) = y := by abel
  have hs := average_walk_endpoint_extension (N := l) hd F x (y - x)
  rw [hxy] at hs
  simp only [Nat.add_sub_cancel_left]
  convert hs using 1
  congr 1

/-- The prefix collision term is exactly the approved constrained partition function. -/
theorem average_colliding_prefix {d M N : ℕ} (hd : 0 < d) (hMN : M ≤ N)
    (h : ℝ) (s : WalkSteps d N) :
    (∑ u : WalkSteps d N,
      if walkPositionAt hd s M hMN = walkPositionAt hd u M hMN
        then Real.exp (h * (walkCollisionCount hd
          (fun j : Fin M => s (Fin.castLE hMN j))
          (fun j : Fin M => u (Fin.castLE hMN j)) : ℝ)) else 0) /
      (2 * (d : ℝ)) ^ N =
    walkPinningConstrainedPartitionFunction hd h (fun j : Fin M => s (Fin.castLE hMN j)) := by
  let a : WalkSteps d M := fun j => s (Fin.castLE hMN j)
  let F (b : WalkSteps d M) : ℝ :=
    if walkPositionAt hd a M le_rfl = walkPositionAt hd b M le_rfl
      then Real.exp (h * (walkCollisionCount hd a b : ℝ)) else 0
  have hs := average_walk_prefix_le hd hMN F
  change _ = (∑ b : WalkSteps d M, F b) / (2 * (d : ℝ)) ^ M
  rw [← hs]
  apply congrArg (fun z : ℝ => z / (2 * (d : ℝ)) ^ N)
  apply Finset.sum_congr rfl
  intro u _
  dsimp only [F, a]
  rw [walkPositionAt_prefix hd hMN s M le_rfl, walkPositionAt_prefix hd hMN u M le_rfl]

/-- The free-end partition is a sum over its last selected collision time. -/
theorem walkPinningPartitionFunction_eq_sum_constrained {d N : ℕ} (hd : 0 < d)
    (h : ℝ) (s : WalkSteps d N) :
    walkPinningPartitionFunction hd h s =
      1 + (1 - Real.exp (-h)) * ∑ k : ↥(Finset.Icc (1 : ℕ) N),
        walkPinningConstrainedPartitionFunction hd h
          (fun j : Fin k.val => s (Fin.castLE (Finset.mem_Icc.mp k.property).2 j)) := by
  unfold walkPinningPartitionFunction
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun u _ => exp_walkCollisionCount_eq_last_marked_sum hd h s u)
  rw [hsum]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, card_walkSteps]
  rw [add_div, div_self (pow_ne_zero N (by positivity)), ← Finset.mul_sum,
    mul_div_assoc, Finset.sum_comm, Finset.sum_div]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  exact average_colliding_prefix hd (Finset.mem_Icc.mp k.property).2 h s

/-- A marked collision followed by a prescribed endpoint factors over the remaining walk segment. -/
theorem average_colliding_prefix_with_endpoint {d M N : ℕ} (hd : 0 < d)
    (hMN : M ≤ N) (h : ℝ) (s : WalkSteps d N) :
    (∑ u : WalkSteps d N,
      if walkPositionAt hd s M hMN = walkPositionAt hd u M hMN ∧
          walkPositionAt hd s N le_rfl = walkPositionAt hd u N le_rfl
        then Real.exp (h * (walkCollisionCount hd
          (fun j : Fin M => s (Fin.castLE hMN j))
          (fun j : Fin M => u (Fin.castLE hMN j)) : ℝ)) else 0) /
      (2 * (d : ℝ)) ^ N =
    walkPinningConstrainedPartitionFunction hd h (fun j : Fin M => s (Fin.castLE hMN j)) *
      simpleWalkTransitionProbability hd (N - M)
        (walkPositionAt hd s N le_rfl - walkPositionAt hd s M hMN) := by
  have hs := average_walk_endpoint_extension_le hd hMN
    (fun b : WalkSteps d M => Real.exp (h * (walkCollisionCount hd
      (fun j : Fin M => s (Fin.castLE hMN j)) b : ℝ)))
    (walkPositionAt hd s M hMN) (walkPositionAt hd s N le_rfl)
  have hp : walkPositionAt hd (fun j : Fin M => s (Fin.castLE hMN j)) M le_rfl =
      walkPositionAt hd s M hMN := walkPositionAt_prefix hd hMN s M le_rfl
  simpa only [walkPinningConstrainedPartitionFunction, hp, eq_comm] using hs

/-- A finite renewal equation for the original, unrescaled constrained function.
It includes N=0 correctly; no artificial time-zero renewal normalization is inserted. -/
theorem walkPinningConstrainedPartitionFunction_eq_renewal_sum {d N : ℕ}
    (hd : 0 < d) (h : ℝ) (s : WalkSteps d N) :
    walkPinningConstrainedPartitionFunction hd h s =
      simpleWalkTransitionProbability hd N (walkPositionAt hd s N le_rfl) +
        (1 - Real.exp (-h)) * ∑ k : ↥(Finset.Icc (1 : ℕ) N),
          walkPinningConstrainedPartitionFunction hd h
            (fun j : Fin k.val => s (Fin.castLE (Finset.mem_Icc.mp k.property).2 j)) *
            simpleWalkTransitionProbability hd (N - k.val)
              (walkPositionAt hd s N le_rfl -
                walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2) := by
  have hpath (u : WalkSteps d N) :
      (if walkPositionAt hd s N le_rfl = walkPositionAt hd u N le_rfl
        then Real.exp (h * (walkCollisionCount hd s u : ℝ)) else 0) =
      (if walkPositionAt hd s N le_rfl = walkPositionAt hd u N le_rfl then (1 : ℝ) else 0) +
        (1 - Real.exp (-h)) * ∑ k : ↥(Finset.Icc (1 : ℕ) N),
          if walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
                walkPositionAt hd u k.val (Finset.mem_Icc.mp k.property).2 ∧
              walkPositionAt hd s N le_rfl = walkPositionAt hd u N le_rfl
            then Real.exp (h * (walkCollisionCount hd
              (fun j : Fin k.val => s (Fin.castLE (Finset.mem_Icc.mp k.property).2 j))
              (fun j : Fin k.val => u (Fin.castLE (Finset.mem_Icc.mp k.property).2 j)) : ℝ))
            else 0 := by
    by_cases hsu : walkPositionAt hd s N le_rfl = walkPositionAt hd u N le_rfl
    · simp only [hsu, ite_true, and_true]
      exact exp_walkCollisionCount_eq_last_marked_sum hd h s u
    · simp only [hsu, ite_false, and_false, Finset.sum_const_zero, mul_zero, zero_add]
  change (∑ u : WalkSteps d N,
    if walkPositionAt hd s N le_rfl = walkPositionAt hd u N le_rfl
      then Real.exp (h * (walkCollisionCount hd s u : ℝ)) else 0) /
        (2 * (d : ℝ)) ^ N = _
  rw [Finset.sum_congr rfl (fun u _ => hpath u)]
  rw [Finset.sum_add_distrib, add_div, ← Finset.mul_sum, mul_div_assoc, Finset.sum_comm]
  congr 1
  · simp only [simpleWalkTransitionProbability, eq_comm]
  · congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    exact average_colliding_prefix_with_endpoint hd (Finset.mem_Icc.mp k.property).2 h s



/-- Subadditivity of a strictly positive real power at most one, including the empty sum. -/
theorem rpow_finset_sum_le_sum_rpow {ι : Type*} (a : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ a, 0 ≤ f i) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑ i ∈ a, f i) ^ γ ≤ ∑ i ∈ a, (f i) ^ γ := by
  classical
  revert hf
  induction a using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty, Real.zero_rpow hγ.ne', le_refl]
  | @insert i a hi ih =>
    intro hf
    have ha (j : ι) (hj : j ∈ a) : 0 ≤ f j := hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (hf i (Finset.mem_insert_self i a))
      (Finset.sum_nonneg ha) hγ.le hγ1).trans (add_le_add le_rfl (ih ha))

/-- The pointwise fractional bound retains the correct positive-time rescaling. -/
theorem walkPinningPartitionFunction_rpow_le_sum_constrained {d N : ℕ}
    (hd : 0 < d) {h γ : ℝ} (hh : 0 ≤ h) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (s : WalkSteps d N) :
    (walkPinningPartitionFunction hd h s) ^ γ ≤
      1 + (1 - Real.exp (-h)) ^ γ * ∑ k : ↥(Finset.Icc (1 : ℕ) N),
        (walkPinningConstrainedPartitionFunction hd h
          (fun j : Fin k.val => s (Fin.castLE (Finset.mem_Icc.mp k.property).2 j))) ^ γ := by
  let F (k : ↥(Finset.Icc (1 : ℕ) N)) : ℝ := walkPinningConstrainedPartitionFunction hd h
    (fun j : Fin k.val => s (Fin.castLE (Finset.mem_Icc.mp k.property).2 j))
  have hF (k : ↥(Finset.Icc (1 : ℕ) N)) : 0 ≤ F k :=
    (walkPinningConstrainedPartitionFunction_pos hd h _).le
  have ha : 0 ≤ 1 - Real.exp (-h) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hh))
  have hsum : 0 ≤ ∑ k, F k := Finset.sum_nonneg (fun k _ => hF k)
  rw [walkPinningPartitionFunction_eq_sum_constrained]
  change (1 + (1 - Real.exp (-h)) * ∑ k, F k) ^ γ ≤ _
  calc
    _ ≤ (1 : ℝ) ^ γ + ((1 - Real.exp (-h)) * ∑ k, F k) ^ γ :=
      Real.rpow_add_le_add_rpow zero_le_one (mul_nonneg ha hsum) hγ.le hγ1
    _ = 1 + (1 - Real.exp (-h)) ^ γ * (∑ k, F k) ^ γ := by
      rw [Real.one_rpow, Real.mul_rpow ha hsum]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (rpow_finset_sum_le_sum_rpow Finset.univ F (fun k _ => hF k) hγ hγ1)
      (Real.rpow_nonneg ha γ))

/-- Averaging the pointwise bound needs only the uniform law of each path prefix. -/
theorem average_walkPinningPartitionFunction_rpow_le {d N : ℕ} (hd : 0 < d)
    {h γ : ℝ} (hh : 0 ≤ h) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑ s : WalkSteps d N, (walkPinningPartitionFunction hd h s) ^ γ) /
      (2 * (d : ℝ)) ^ N ≤
    1 + (1 - Real.exp (-h)) ^ γ * ∑ k : ↥(Finset.Icc (1 : ℕ) N),
      (∑ a : WalkSteps d k.val, (walkPinningConstrainedPartitionFunction hd h a) ^ γ) /
        (2 * (d : ℝ)) ^ k.val := by
  let F (s : WalkSteps d N) (k : ↥(Finset.Icc (1 : ℕ) N)) : ℝ :=
    (walkPinningConstrainedPartitionFunction hd h
      (fun j : Fin k.val => s (Fin.castLE (Finset.mem_Icc.mp k.property).2 j))) ^ γ
  calc
    _ ≤ (∑ s : WalkSteps d N,
        (1 + (1 - Real.exp (-h)) ^ γ * ∑ k : ↥(Finset.Icc (1 : ℕ) N), F s k)) /
        (2 * (d : ℝ)) ^ N :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun s _ =>
        walkPinningPartitionFunction_rpow_le_sum_constrained hd hh hγ hγ1 s))
        (pow_nonneg (by positivity) _)
    _ = 1 + (1 - Real.exp (-h)) ^ γ * ∑ k : ↥(Finset.Icc (1 : ℕ) N),
        (∑ s : WalkSteps d N, F s k) / (2 * (d : ℝ)) ^ N := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, card_walkSteps, add_div, div_self (pow_ne_zero N (by positivity)),
        ← Finset.mul_sum, mul_div_assoc, Finset.sum_comm, Finset.sum_div]
    _ = _ := by
      congr 2
      apply Finset.sum_congr rfl
      intro k _
      exact average_walk_prefix_le hd (Finset.mem_Icc.mp k.property).2
        (fun a => (walkPinningConstrainedPartitionFunction hd h a) ^ γ)


/-- The literal transition probabilities form a finite-support probability law. -/
theorem hasSum_simpleWalkTransitionProbability {d : ℕ} (hd : 0 < d) (N : ℕ) :
    HasSum (simpleWalkTransitionProbability hd N) 1 := by
  let P := simpleWalkKernel hd ^ N
  have hs : HasSum (fun x : LatticeSite d => P.coeff x)
      (∑ x ∈ P.coeff.support, P.coeff x) :=
    hasSum_sum_of_ne_finset_zero (fun x hx => not_not.mp
      (fun hne => hx (Finsupp.mem_support_iff.mpr hne)))
  have hm : (∑ x ∈ P.coeff.support, P.coeff x) = 1 := by
    calc
      _ = kernelMass P := (kernelMass_eq_sum P).symm
      _ = 1 := by simp only [P, map_pow, simpleWalkKernel_mass hd, one_pow]
  simp only [hm] at hs
  have hp : simpleWalkTransitionProbability hd N = fun x => P.coeff x :=
    funext (fun x => simpleWalkTransitionProbability_eq_coeff hd N x)
  rw [hp]
  exact hs

theorem tsum_simpleWalkTransitionProbability {d : ℕ} (hd : 0 < d) (N : ℕ) :
    (∑' x : LatticeSite d, simpleWalkTransitionProbability hd N x) = 1 :=
  (hasSum_simpleWalkTransitionProbability hd N).tsum_eq

theorem simpleWalkTransitionProbability_le_one {d : ℕ} (hd : 0 < d)
    (N : ℕ) (x : LatticeSite d) : simpleWalkTransitionProbability hd N x ≤ 1 := by
  rw [← tsum_simpleWalkTransitionProbability hd N]
  exact (hasSum_simpleWalkTransitionProbability hd N).summable.le_tsum x
    (fun y _ => simpleWalkTransitionProbability_nonneg hd N y)

theorem simpleWalkTransitionProbability_endpoint_pos {d N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) :
    0 < simpleWalkTransitionProbability hd N (walkPositionAt hd s N le_rfl) := by
  rw [← walkPinningConstrainedPartitionFunction_zero_reward hd s]
  exact walkPinningConstrainedPartitionFunction_pos hd 0 s

theorem walkCollisionProbability_le_one {d : ℕ} (hd : 0 < d) (N : ℕ) :
    walkCollisionProbability hd N ≤ 1 := by
  rw [walkCollisionProbability_eq_return_coeff, ← simpleWalkTransitionProbability_eq_coeff]
  exact simpleWalkTransitionProbability_le_one hd (2 * N) 0


/-- Reindexing the approved physical times by the finite increment carrier. -/
theorem walkCollisionCount_eq_fin {d N : ℕ} (hd : 0 < d) (s t : WalkSteps d N) :
    walkCollisionCount hd s t = ∑ j : Fin N,
      if walkPositionAt hd s (j.val + 1) (by omega) =
          walkPositionAt hd t (j.val + 1) (by omega) then 1 else 0 := by
  unfold walkCollisionCount
  exact ((timeIndexEquiv N).sum_comp (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
    if walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
        walkPositionAt hd t k.val (Finset.mem_Icc.mp k.property).2 then (1 : ℕ) else 0)).symm

/-- Coincident endpoints followed by the same increments give a collision at every new time. -/
theorem walkCollisionCount_append_same_tail {d M R : ℕ} (hd : 0 < d)
    (a t : WalkSteps d M) (b : WalkSteps d R)
    (hat : walkPositionAt hd a M le_rfl = walkPositionAt hd t M le_rfl) :
    walkCollisionCount hd (Fin.append a b) (Fin.append t b) = walkCollisionCount hd a t + R := by
  rw [walkCollisionCount_eq_fin, Fin.sum_univ_add]
  congr 1
  · rw [walkCollisionCount_eq_fin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.val_castAdd,
      walkPositionAt_append_left hd a b (j.val + 1) (by omega),
      walkPositionAt_append_left hd t b (j.val + 1) (by omega)]
  · calc
      _ = ∑ _j : Fin R, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        have hc : walkPositionAt hd (Fin.append a b) (M + (j.val + 1)) (by omega) =
            walkPositionAt hd (Fin.append t b) (M + (j.val + 1)) (by omega) := by
          rw [walkPositionAt_append_right hd a b (j.val + 1) (by omega),
            walkPositionAt_append_right hd t b (j.val + 1) (by omega), hat]
        have hc' : walkPositionAt hd (Fin.append a b) ((Fin.natAdd M j).val + 1) (by omega) =
            walkPositionAt hd (Fin.append t b) ((Fin.natAdd M j).val + 1) (by omega) := by
          convert hc using 1 <;> congr 1
        exact ite_eq_left hc'
      _ = R := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]

/-- A prescribed matching suffix costs its ordinary walk probability and earns one reward per step. -/
theorem walkPinningConstrainedPartitionFunction_append_ge {d M R : ℕ}
    (hd : 0 < d) (h : ℝ) (a : WalkSteps d M) (b : WalkSteps d R) :
    Real.exp (h * (R : ℝ)) / (2 * (d : ℝ)) ^ R *
      walkPinningConstrainedPartitionFunction hd h a ≤
        walkPinningConstrainedPartitionFunction hd h (Fin.append a b) := by
  let e : WalkSteps d M × WalkSteps d R ≃ WalkSteps d (M + R) := Fin.appendEquiv M R
  let F (u : WalkSteps d M) (v : WalkSteps d R) : ℝ :=
    if walkPositionAt hd (Fin.append a b) (M + R) le_rfl =
        walkPositionAt hd (Fin.append u v) (M + R) le_rfl
      then Real.exp (h * (walkCollisionCount hd (Fin.append a b) (Fin.append u v) : ℝ)) else 0
  have hF (u : WalkSteps d M) (v : WalkSteps d R) : 0 ≤ F u v := by
    dsimp only [F]
    split_ifs <;> positivity
  have hterm (u : WalkSteps d M) :
      (if walkPositionAt hd a M le_rfl = walkPositionAt hd u M le_rfl
        then Real.exp (h * (R : ℝ)) * Real.exp (h * (walkCollisionCount hd a u : ℝ)) else 0) ≤
        ∑ v : WalkSteps d R, F u v := by
    apply le_trans _ (Finset.single_le_sum (fun v _ => hF u v) (Finset.mem_univ b))
    by_cases hau : walkPositionAt hd a M le_rfl = walkPositionAt hd u M le_rfl
    · rw [ite_eq_left hau]
      have hend : walkPositionAt hd (Fin.append a b) (M + R) le_rfl =
          walkPositionAt hd (Fin.append u b) (M + R) le_rfl := by
        rw [walkPositionAt_append_right hd a b R le_rfl,
          walkPositionAt_append_right hd u b R le_rfl, hau]
      dsimp only [F]
      rw [ite_eq_left hend, walkCollisionCount_append_same_tail hd a u b hau,
        Nat.cast_add, mul_add, Real.exp_add, mul_comm]
    · rw [ite_eq_right hau]
      exact hF u b
  have hnum : (∑ u : WalkSteps d M,
      if walkPositionAt hd a M le_rfl = walkPositionAt hd u M le_rfl
        then Real.exp (h * (R : ℝ)) * Real.exp (h * (walkCollisionCount hd a u : ℝ)) else 0) =
      Real.exp (h * (R : ℝ)) * ∑ u : WalkSteps d M,
        if walkPositionAt hd a M le_rfl = walkPositionAt hd u M le_rfl
          then Real.exp (h * (walkCollisionCount hd a u : ℝ)) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    split_ifs <;> simp only [mul_zero]
  calc
    _ = (∑ u : WalkSteps d M,
        if walkPositionAt hd a M le_rfl = walkPositionAt hd u M le_rfl
          then Real.exp (h * (R : ℝ)) * Real.exp (h * (walkCollisionCount hd a u : ℝ)) else 0) /
          (2 * (d : ℝ)) ^ (M + R) := by
      rw [hnum, walkPinningConstrainedPartitionFunction, pow_add]
      ring
    _ ≤ (∑ u : WalkSteps d M, ∑ v : WalkSteps d R, F u v) /
        (2 * (d : ℝ)) ^ (M + R) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun u _ => hterm u)) (pow_nonneg (by positivity) _)
    _ = _ := by
      rw [← Fintype.sum_prod_type (fun p : WalkSteps d M × WalkSteps d R => F p.1 p.2)]
      exact congrArg (fun z : ℝ => z / (2 * (d : ℝ)) ^ (M + R))
        (e.sum_comp (fun w : WalkSteps d (M + R) =>
          if walkPositionAt hd (Fin.append a b) (M + R) le_rfl = walkPositionAt hd w (M + R) le_rfl
            then Real.exp (h * (walkCollisionCount hd (Fin.append a b) w : ℝ)) else 0))

/-- The suffix bound holds between any two horizons, without a parity restriction. -/
theorem walkPinningConstrainedPartitionFunction_prefix_ge {d M N : ℕ}
    (hd : 0 < d) (hMN : M ≤ N) (h : ℝ) (s : WalkSteps d N) :
    Real.exp (h * ((N - M : ℕ) : ℝ)) / (2 * (d : ℝ)) ^ (N - M) *
      walkPinningConstrainedPartitionFunction hd h (fun j : Fin M => s (Fin.castLE hMN j)) ≤
        walkPinningConstrainedPartitionFunction hd h s := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hMN
  have hs := walkPinningConstrainedPartitionFunction_append_ge hd h
    (fun j => s (Fin.castAdd l j)) (fun j => s (Fin.natAdd M j))
  have hp : (fun j : Fin M => s (Fin.castLE hMN j)) =
      (fun j : Fin M => s (Fin.castAdd l j)) := by
    funext j
    exact congrArg s (Fin.ext rfl)
  rw [hp]
  simpa only [Fin.append_castAdd_natAdd, Nat.add_sub_cancel_left] using hs

end
end LeanPractice.PathOverlap.Internal
