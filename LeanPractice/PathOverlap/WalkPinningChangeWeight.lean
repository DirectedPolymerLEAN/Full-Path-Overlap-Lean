module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.ChangeMatrixEntry
public import LeanPractice.PathOverlap.Frozen.WalkPinning.BlockQuadraticForm
public import LeanPractice.PathOverlap.Frozen.WalkPinning.ChangeEpsilon
public import LeanPractice.PathOverlap.Frozen.WalkPinning.ChangeWeight
public import LeanPractice.PathOverlap.WalkPinningCoarseGraining
import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal
public section

@[simp] theorem walkPinningChangeMatrixEntry_diag (L : ℕ+)
    (i : ↥(Finset.Icc (1 : ℕ) (L : ℕ))) :
    walkPinningChangeMatrixEntry L i i = 0 := by
  unfold walkPinningChangeMatrixEntry
  exact ite_eq_left rfl

theorem walkPinningChangeMatrixEntry_of_ne (L : ℕ+)
    {i j : ↥(Finset.Icc (1 : ℕ) (L : ℕ))} (hij : i ≠ j) :
    walkPinningChangeMatrixEntry L i j =
      (Real.sqrt (((L : ℕ) : ℝ) * Real.log ((L : ℕ) : ℝ)))⁻¹ *
        (Real.sqrt (|((j.val : ℕ) : ℝ) - ((i.val : ℕ) : ℝ)|))⁻¹ := by
  unfold walkPinningChangeMatrixEntry
  exact ite_eq_right hij

theorem walkPinningChangeMatrixEntry_nonneg (L : ℕ+)
    (i j : ↥(Finset.Icc (1 : ℕ) (L : ℕ))) :
    0 ≤ walkPinningChangeMatrixEntry L i j := by
  unfold walkPinningChangeMatrixEntry
  split_ifs
  · exact le_refl 0
  · exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem walkPinningChangeMatrixEntry_comm (L : ℕ+)
    (i j : ↥(Finset.Icc (1 : ℕ) (L : ℕ))) :
    walkPinningChangeMatrixEntry L i j = walkPinningChangeMatrixEntry L j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · rw [walkPinningChangeMatrixEntry_of_ne L hij,
      walkPinningChangeMatrixEntry_of_ne L (Ne.symm hij), abs_sub_comm]

theorem walkPinningChangeMatrixEntry_pos (L : ℕ+) (hL : 1 < (L : ℕ))
    {i j : ↥(Finset.Icc (1 : ℕ) (L : ℕ))} (hij : i ≠ j) :
    0 < walkPinningChangeMatrixEntry L i j := by
  have hLr : (1 : ℝ) < (L : ℕ) := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < (L : ℕ) := lt_trans zero_lt_one hLr
  have hdiff : ((j.val : ℕ) : ℝ) - ((i.val : ℕ) : ℝ) ≠ 0 := by
    intro he
    apply hij
    apply Subtype.ext
    exact_mod_cast (sub_eq_zero.mp he).symm
  rw [walkPinningChangeMatrixEntry_of_ne L hij]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hL0 (Real.log_pos hLr))))
    (inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hdiff)))

@[simp] theorem walkPinningChangeMatrixEntry_one
    (i j : ↥(Finset.Icc (1 : ℕ) 1)) : walkPinningChangeMatrixEntry 1 i j = 0 := by
  have hij : i = j := Subtype.ext (by
    have hi := Finset.mem_Icc.mp i.property
    have hj := Finset.mem_Icc.mp j.property
    omega)
  subst j
  exact walkPinningChangeMatrixEntry_diag 1 i

@[simp] theorem walkPinningBlockQuadraticForm_one {d N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) (k : ℕ+) (hk : (k : ℕ) * (1 : ℕ) ≤ N) :
    walkPinningBlockQuadraticForm hd 1 s k hk = 0 := by
  unfold walkPinningBlockQuadraticForm
  rw [neg_eq_zero]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [walkPinningChangeMatrixEntry_one i j, zero_mul]

theorem average_walk_indicator_nonneg {d N : ℕ} (hd : 0 < d)
    (p : WalkSteps d N → Prop) [DecidablePred p] :
    0 ≤ (∑ s : WalkSteps d N, if p s then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ N := by
  exact div_nonneg (Finset.sum_nonneg (fun s _ => by split_ifs <;> norm_num))
    (pow_nonneg (by positivity) N)

theorem average_walk_indicator_le_one {d N : ℕ} (hd : 0 < d)
    (p : WalkSteps d N → Prop) [DecidablePred p] :
    (∑ s : WalkSteps d N, if p s then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ N ≤ 1 := by
  rw [div_le_one (pow_pos (by positivity) N)]
  calc
    _ ≤ ∑ _s : WalkSteps d N, (1 : ℝ) :=
      Finset.sum_le_sum (fun s _ => by split_ifs <;> norm_num)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, card_walkSteps]

theorem average_walk_indicator_pos_of_mem {d N : ℕ} (hd : 0 < d)
    (p : WalkSteps d N → Prop) [DecidablePred p] (s : WalkSteps d N) (hs : p s) :
    0 < (∑ u : WalkSteps d N, if p u then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ N := by
  apply div_pos _ (pow_pos (by positivity) N)
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun u : WalkSteps d N => if p u then (1 : ℝ) else 0)
    (fun u _ => by split_ifs <;> norm_num) (Finset.mem_univ s)
  rw [ite_eq_left hs] at hle
  exact lt_of_lt_of_le zero_lt_one hle

theorem walkPinningChangeEpsilon_nonneg {d : ℕ} (hd : 0 < d) (L : ℕ+)
    (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) :
    0 ≤ walkPinningChangeEpsilon hd L K γ hγ hγ1 := by
  exact Real.rpow_nonneg (average_walk_indicator_nonneg hd _) _

theorem walkPinningChangeEpsilon_le_one {d : ℕ} (hd : 0 < d) (L : ℕ+)
    (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) :
    walkPinningChangeEpsilon hd L K γ hγ hγ1 ≤ 1 := by
  exact Real.rpow_le_one (average_walk_indicator_nonneg hd _)
    (average_walk_indicator_le_one hd _) (div_pos (sub_pos.mpr hγ1) hγ).le

theorem walkPinningChangeEpsilon_pos_of_tail {d : ℕ} (hd : 0 < d) (L : ℕ+)
    (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (s : WalkSteps d (L : ℕ))
    (hs : K < walkPinningBlockQuadraticForm hd L s 1 (by simp)) :
    0 < walkPinningChangeEpsilon hd L K γ hγ hγ1 := by
  exact Real.rpow_pos_of_pos (average_walk_indicator_pos_of_mem hd _ s hs) _

theorem walkPinningChangeEpsilon_eq_zero_of_no_tail {d : ℕ} (hd : 0 < d) (L : ℕ+)
    (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (h : ∀ s : WalkSteps d (L : ℕ), walkPinningBlockQuadraticForm hd L s 1 (by simp) ≤ K) :
    walkPinningChangeEpsilon hd L K γ hγ hγ1 = 0 := by
  unfold walkPinningChangeEpsilon
  have hs : (∑ s : WalkSteps d (L : ℕ),
      if K < walkPinningBlockQuadraticForm hd L s 1 (by simp) then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero (fun s _ => ite_eq_right (not_lt.mpr (h s)))
  rw [hs, zero_div]
  exact Real.zero_rpow (div_pos (sub_pos.mpr hγ1) hγ).ne'

@[simp] theorem walkPinningChangeWeight_empty {d N : ℕ} (hd : 0 < d) (L : ℕ+)
    (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (s : WalkSteps d N)
    (hI : ∀ k ∈ (∅ : Finset ℕ+), (k : ℕ) * (L : ℕ) ≤ N) :
    walkPinningChangeWeight hd L K γ hγ hγ1 s ∅ hI = 1 := by
  simp [walkPinningChangeWeight]

theorem walkPinningChangeWeight_nonneg {d N : ℕ} (hd : 0 < d) (L : ℕ+)
    (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (s : WalkSteps d N) (I : Finset ℕ+)
    (hI : ∀ k ∈ I, (k : ℕ) * (L : ℕ) ≤ N) :
    0 ≤ walkPinningChangeWeight hd L K γ hγ hγ1 s I hI := by
  apply Finset.prod_nonneg
  intro k _
  split_ifs
  · exact walkPinningChangeEpsilon_nonneg hd L K γ hγ hγ1
  · exact zero_le_one

theorem walkPinningChangeWeight_le_one {d N : ℕ} (hd : 0 < d) (L : ℕ+)
    (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (s : WalkSteps d N) (I : Finset ℕ+)
    (hI : ∀ k ∈ I, (k : ℕ) * (L : ℕ) ≤ N) :
    walkPinningChangeWeight hd L K γ hγ hγ1 s I hI ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro k _
    split_ifs
    · exact walkPinningChangeEpsilon_nonneg hd L K γ hγ hγ1
    · exact zero_le_one
  · intro k _
    split_ifs
    · exact walkPinningChangeEpsilon_le_one hd L K γ hγ hγ1
    · exact le_refl 1

/-- The physical increment at time j+1 is exactly the j-th stored walk step. -/
theorem walkPositionAt_add_step {d N : ℕ} (hd : 0 < d) (s : WalkSteps d N) (j : Fin N) :
    walkPositionAt hd s (j.val + 1) (Nat.succ_le_of_lt j.isLt) =
      walkPositionAt hd s j.val j.isLt.le + stepDisplacement (s j) := by
  rw [← walkPositionAt_prefix hd (Nat.succ_le_of_lt j.isLt) s (j.val + 1) le_rfl,
    walkPositionAt_endpoint_sum, Fin.sum_univ_castSucc,
    ← walkPositionAt_prefix hd j.isLt.le s j.val le_rfl, walkPositionAt_endpoint_sum]
  rfl

theorem walkPositionAt_step_difference {d N : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) (j : Fin N) (r : Fin d) :
    walkPositionAt hd s (j.val + 1) (Nat.succ_le_of_lt j.isLt) r -
      walkPositionAt hd s j.val j.isLt.le r = stepDisplacement (s j) r := by
  have he := congrFun (walkPositionAt_add_step hd s j) r
  change walkPositionAt hd s (j.val + 1) _ r =
    walkPositionAt hd s j.val _ r + stepDisplacement (s j) r at he
  rw [he, add_sub_cancel_left]

theorem walkPositionAt_increment {d N t : ℕ} (hd : 0 < d)
    (s : WalkSteps d N) (ht : 0 < t) (htN : t ≤ N) (r : Fin d) :
    walkPositionAt hd s t htN r -
      walkPositionAt hd s (t - 1) ((Nat.sub_le t 1).trans htN) r =
        stepDisplacement (s ⟨t - 1, by omega⟩) r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  exact walkPositionAt_step_difference hd s ⟨n, by omega⟩ r

theorem step_index_in_complete_block {N : ℕ} (L k : ℕ+)
    (hk : (k : ℕ) * (L : ℕ) ≤ N) (i : Fin (L : ℕ)) :
    ((k : ℕ) - 1) * (L : ℕ) + i.val < N := by
  calc
    _ < ((k : ℕ) - 1) * (L : ℕ) + (L : ℕ) := Nat.add_lt_add_left i.isLt _
    _ = (((k : ℕ) - 1) + 1) * (L : ℕ) := by rw [Nat.add_mul, one_mul]
    _ = (k : ℕ) * (L : ℕ) := congrArg (fun a : ℕ => a * (L : ℕ))
      (Nat.sub_add_cancel (show (1 : ℕ) ≤ (k : ℕ) from k.property))
    _ ≤ N := hk

theorem positive_time_in_complete_block {N : ℕ} (L k : ℕ+)
    (hk : (k : ℕ) * (L : ℕ) ≤ N) (a : ↥(Finset.Icc (1 : ℕ) (L : ℕ))) :
    0 < ((k : ℕ) - 1) * (L : ℕ) + a.val ∧
      ((k : ℕ) - 1) * (L : ℕ) + a.val ≤ N := by
  have ha := Finset.mem_Icc.mp a.property
  have h := step_index_in_complete_block L k hk
    (⟨a.val - 1, by omega⟩ : Fin (L : ℕ))
  change ((k : ℕ) - 1) * (L : ℕ) + (a.val - 1) < N at h
  constructor <;> omega

/-- Removing the increments outside a complete block preserves its quadratic form. -/
theorem walkPinningBlockQuadraticForm_eq_first_block {d N : ℕ} (hd : 0 < d)
    (L : ℕ+) (s : WalkSteps d N) (k : ℕ+) (hk : (k : ℕ) * (L : ℕ) ≤ N) :
    walkPinningBlockQuadraticForm hd L s k hk =
      walkPinningBlockQuadraticForm hd L
        (fun i : Fin (L : ℕ) => s ⟨((k : ℕ) - 1) * (L : ℕ) + i.val,
          step_index_in_complete_block L k hk i⟩) 1 (by simp) := by
  let v : WalkSteps d (L : ℕ) := fun i =>
    s ⟨((k : ℕ) - 1) * (L : ℕ) + i.val, step_index_in_complete_block L k hk i⟩
  change walkPinningBlockQuadraticForm hd L s k hk = walkPinningBlockQuadraticForm hd L v 1 _
  unfold walkPinningBlockQuadraticForm
  dsimp only
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun a : ℝ => walkPinningChangeMatrixEntry L i j * a)
  apply Finset.sum_congr rfl
  intro r _
  have hinc (a : ↥(Finset.Icc (1 : ℕ) (L : ℕ))) :
      ((walkPositionAt hd s (((k : ℕ) - 1) * (L : ℕ) + a.val)
          (positive_time_in_complete_block L k hk a).2 r -
        walkPositionAt hd s (((k : ℕ) - 1) * (L : ℕ) + a.val - 1)
          ((Nat.sub_le _ 1).trans (positive_time_in_complete_block L k hk a).2) r : ℤ) : ℝ) =
      ((walkPositionAt hd v a.val (Finset.mem_Icc.mp a.property).2 r -
        walkPositionAt hd v (a.val - 1)
          ((Nat.sub_le a.val 1).trans (Finset.mem_Icc.mp a.property).2) r : ℤ) : ℝ) := by
    have ha := Finset.mem_Icc.mp a.property
    have ht : 0 < ((k : ℕ) - 1) * (L : ℕ) + a.val := by omega
    rw [walkPositionAt_increment hd s ht, walkPositionAt_increment hd v (by omega)]
    apply congrArg (fun q : Fin d × Bool => ((stepDisplacement q r : ℤ) : ℝ))
    change s _ = s _
    congr 1
    apply Fin.ext
    change ((k : ℕ) - 1) * (L : ℕ) + a.val - 1 =
      ((k : ℕ) - 1) * (L : ℕ) + (a.val - 1)
    omega
  rw [hinc i, hinc j]
  norm_num only [PNat.val_ofNat, Nat.sub_self, Nat.zero_mul, Nat.zero_add]

/-- Every observed tail event in any complete block supplies a first-block witness. -/
theorem walkPinningChangeEpsilon_pos_of_block_tail {d N : ℕ} (hd : 0 < d)
    (L : ℕ+) (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (s : WalkSteps d N)
    (k : ℕ+) (hk : (k : ℕ) * (L : ℕ) ≤ N)
    (hs : K < walkPinningBlockQuadraticForm hd L s k hk) :
    0 < walkPinningChangeEpsilon hd L K γ hγ hγ1 := by
  rw [walkPinningBlockQuadraticForm_eq_first_block hd L s k hk] at hs
  exact walkPinningChangeEpsilon_pos_of_tail hd L K γ hγ hγ1 _ hs

/-- The literal source weight is positive even when its defining tail probability is zero. -/
theorem walkPinningChangeWeight_pos {d N : ℕ} (hd : 0 < d) (L : ℕ+)
    (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (s : WalkSteps d N) (I : Finset ℕ+)
    (hI : ∀ k ∈ I, (k : ℕ) * (L : ℕ) ≤ N) :
    0 < walkPinningChangeWeight hd L K γ hγ hγ1 s I hI := by
  apply Finset.prod_pos
  intro k _
  split_ifs with htail
  · exact walkPinningChangeEpsilon_pos_of_block_tail hd L K γ hγ hγ1 s _ _ htail
  · exact zero_lt_one

/-- Reordering a finite walk into consecutive equal-length blocks preserves the sum. -/
theorem sum_walk_blocks (d m ℓ : ℕ) (F : (Fin m → WalkSteps d ℓ) → ℝ) :
    (∑ s : WalkSteps d (m * ℓ), F (fun i j => s (finProdFinEquiv (i, j)))) =
      ∑ v : Fin m → WalkSteps d ℓ, F v := by
  let e : WalkSteps d (m * ℓ) ≃ (Fin m → WalkSteps d ℓ) :=
    (Equiv.arrowCongr (finProdFinEquiv : Fin m × Fin ℓ ≃ Fin (m * ℓ)).symm
      (Equiv.refl (Fin d × Bool))).trans (Equiv.curry (Fin m) (Fin ℓ) (Fin d × Bool))
  change (∑ s : WalkSteps d (m * ℓ), F (e s)) = ∑ v, F v
  exact e.sum_comp F

/-- Uniform averaging of a product of functions of separate blocks factorizes. -/
theorem average_walk_block_product {d m ℓ : ℕ} (_hd : 0 < d)
    (H : Fin m → WalkSteps d ℓ → ℝ) :
    (∑ s : WalkSteps d (m * ℓ), ∏ i : Fin m,
      H i (fun j => s (finProdFinEquiv (i, j)))) / (2 * (d : ℝ)) ^ (m * ℓ) =
      ∏ i : Fin m, ((∑ u : WalkSteps d ℓ, H i u) / (2 * (d : ℝ)) ^ ℓ) := by
  rw [sum_walk_blocks d m ℓ (fun v => ∏ i, H i (v i)), ← Fintype.prod_sum]
  have hD : (2 * (d : ℝ)) ^ (m * ℓ) = ∏ _i : Fin m, (2 * (d : ℝ)) ^ ℓ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm ℓ m]
  rw [hD]
  exact (Finset.prod_div_distrib (fun i : Fin m => ∑ u : WalkSteps d ℓ, H i u)
    (fun _i : Fin m => (2 * (d : ℝ)) ^ ℓ)).symm

theorem walkPinningBlockQuadraticForm_eq_indexed_block {d m : ℕ} (hd : 0 < d)
    (L : ℕ+) (s : WalkSteps d (m * (L : ℕ))) (i : Fin m) :
    walkPinningBlockQuadraticForm hd L s (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+)
        (Nat.mul_le_mul_right (L : ℕ) i.isLt) =
      walkPinningBlockQuadraticForm hd L
        (fun j => s (finProdFinEquiv (i, j))) 1 (by simp) := by
  let k : ℕ+ := ⟨i.val + 1, Nat.succ_pos _⟩
  have hk : (k : ℕ) * (L : ℕ) ≤ m * (L : ℕ) := Nat.mul_le_mul_right (L : ℕ) i.isLt
  have hv : (fun j : Fin (L : ℕ) => s ⟨((k : ℕ) - 1) * (L : ℕ) + j.val,
      step_index_in_complete_block L k hk j⟩) =
      (fun j : Fin (L : ℕ) => s (finProdFinEquiv (i, j))) := by
    funext j
    apply congrArg s
    apply Fin.ext
    change (i.val + 1 - 1) * (L : ℕ) + j.val = j.val + (L : ℕ) * i.val
    rw [Nat.add_sub_cancel, Nat.mul_comm, Nat.add_comm]
  exact (walkPinningBlockQuadraticForm_eq_first_block hd L s k hk).trans
    (congrArg (fun v : WalkSteps d (L : ℕ) => walkPinningBlockQuadraticForm hd L v 1 (by simp)) hv)

theorem average_walk_ite {d N : ℕ} (hd : 0 < d)
    (p : WalkSteps d N → Prop) [DecidablePred p] (a b : ℝ) :
    (∑ s : WalkSteps d N, if p s then a else b) / (2 * (d : ℝ)) ^ N =
      ((∑ s : WalkSteps d N, if p s then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ N) * a +
        (1 - (∑ s : WalkSteps d N, if p s then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ N) * b := by
  have he (s : WalkSteps d N) : (if p s then a else b) =
      (if p s then (1 : ℝ) else 0) * a + (1 - if p s then (1 : ℝ) else 0) * b := by
    by_cases h : p s <;> simp only [h, ite_true, ite_false, one_mul, zero_mul,
      sub_self, zero_add, sub_zero, add_zero]
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, card_walkSteps]
  have hD : (2 * (d : ℝ)) ^ N ≠ 0 := pow_ne_zero N (by positivity)
  field_simp [hD]

/-- The one-block cost bound includes a zero tail; it assumes no positive tail probability. -/
theorem average_first_block_inverse_change_weight_le_two {d : ℕ} (hd : 0 < d)
    (L : ℕ+) (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) :
    (∑ s : WalkSteps d (L : ℕ),
      (if K < walkPinningBlockQuadraticForm hd L s 1 (by simp)
        then walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1) ^ (-γ / (1 - γ))) /
      (2 * (d : ℝ)) ^ (L : ℕ) ≤ 2 := by
  let p (s : WalkSteps d (L : ℕ)) : Prop := K < walkPinningBlockQuadraticForm hd L s 1 (by simp)
  let q : ℝ := (∑ s : WalkSteps d (L : ℕ), if p s then (1 : ℝ) else 0) /
    (2 * (d : ℝ)) ^ (L : ℕ)
  have hq0 : 0 ≤ q := average_walk_indicator_nonneg hd p
  have hD : (2 * (d : ℝ)) ^ (L : ℕ) ≠ 0 := pow_ne_zero _ (by positivity)
  by_cases hq : q = 0
  · have hnone (s : WalkSteps d (L : ℕ)) : ¬ p s := by
      intro hs
      have hp : 0 < q := average_walk_indicator_pos_of_mem hd p s hs
      exact hp.ne' hq
    have hsum : (∑ s : WalkSteps d (L : ℕ),
        (if p s then walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1) ^ (-γ / (1 - γ))) =
        (2 * (d : ℝ)) ^ (L : ℕ) := by
      simp only [hnone, ite_false, Real.one_rpow, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, card_walkSteps]
    change (∑ s : WalkSteps d (L : ℕ),
      (if p s then walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1) ^ (-γ / (1 - γ))) /
        (2 * (d : ℝ)) ^ (L : ℕ) ≤ 2
    rw [hsum, div_self hD]
    norm_num
  · have hp : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
    have hexp : ((1 - γ) / γ) * (-γ / (1 - γ)) = (-1 : ℝ) := by
      field_simp [hγ.ne', (sub_pos.mpr hγ1).ne']
    have heps : (walkPinningChangeEpsilon hd L K γ hγ hγ1) ^ (-γ / (1 - γ)) = q⁻¹ := by
      change (q ^ ((1 - γ) / γ)) ^ (-γ / (1 - γ)) = q⁻¹
      rw [← Real.rpow_mul hq0, hexp, Real.rpow_neg_one]
    have hpoint (s : WalkSteps d (L : ℕ)) :
        (if p s then walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1) ^ (-γ / (1 - γ)) =
        if p s then (walkPinningChangeEpsilon hd L K γ hγ hγ1) ^ (-γ / (1 - γ)) else 1 := by
      by_cases hs : p s <;> simp only [hs, ite_true, ite_false, Real.one_rpow]
    change (∑ s : WalkSteps d (L : ℕ),
      (if p s then walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1) ^ (-γ / (1 - γ))) /
        (2 * (d : ℝ)) ^ (L : ℕ) ≤ 2
    simp_rw [hpoint]
    rw [average_walk_ite hd p, heps]
    change q * q⁻¹ + (1 - q) * 1 ≤ 2
    rw [mul_inv_cancel₀ hp.ne', mul_one]
    linarith only [hq0]

/-- A finite product over positive block labels can be indexed by their stored block indices. -/
theorem prod_selected_positive_blocks {m : ℕ} (I : Finset ℕ+)
    (hI : ∀ k ∈ I, (k : ℕ) ≤ m) (f : I → ℝ) :
    (∏ k : I, f k) = ∏ i : Fin m,
      if hi : (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+) ∈ I then
        f ⟨⟨i.val + 1, Nat.succ_pos _⟩, hi⟩ else 1 := by
  let e (k : I) : Fin m := ⟨(k.val : ℕ) - 1, by
    exact lt_of_lt_of_le (Nat.sub_lt k.val.property zero_lt_one) (hI k.val k.property)⟩
  let J : Finset (Fin m) := Finset.univ.filter (fun i => (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+) ∈ I)
  have hlabel (k : I) : (⟨(e k).val + 1, Nat.succ_pos _⟩ : ℕ+) = k.val := by
    apply Subtype.ext
    exact Nat.sub_add_cancel (show (1 : ℕ) ≤ (k.val : ℕ) from k.val.property)
  calc
    _ = ∏ i ∈ J, if hi : (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+) ∈ I then
          f ⟨⟨i.val + 1, Nat.succ_pos _⟩, hi⟩ else 1 := by
      apply Finset.prod_bij (fun k _ => e k)
      · intro k _
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hlabel k]
        exact k.property
      · intro a _ b _ he
        apply Subtype.ext
        apply Subtype.ext
        have hh := congrArg Fin.val he
        change (a.val : ℕ) - 1 = (b.val : ℕ) - 1 at hh
        have ha := Nat.sub_add_cancel (show (1 : ℕ) ≤ (a.val : ℕ) from a.val.property)
        have hb := Nat.sub_add_cancel (show (1 : ℕ) ≤ (b.val : ℕ) from b.val.property)
        exact ha.symm.trans ((congrArg (fun n : ℕ => n + 1) hh).trans hb)
      · intro i hi
        let k : I := ⟨⟨i.val + 1, Nat.succ_pos _⟩, (Finset.mem_filter.mp hi).2⟩
        refine ⟨k, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        change i.val + 1 - 1 = i.val
        exact Nat.add_sub_cancel i.val 1
      · intro k _
        have hm : (⟨(e k).val + 1, Nat.succ_pos _⟩ : ℕ+) ∈ I := by
          rw [hlabel k]
          exact k.property
        rw [dite_eq_left hm]
        apply congrArg f
        exact Subtype.ext (hlabel k).symm
    _ = _ := by
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro i _ hi
      have hn : ¬ (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+) ∈ I := by
        intro hm
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      exact dite_eq_right hn

/-- The source change weight is a product of functions of independent finite blocks. -/
theorem walkPinningChangeWeight_eq_block_product {d m : ℕ} (hd : 0 < d) (L : ℕ+)
    (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (s : WalkSteps d (m * (L : ℕ)))
    (I : Finset ℕ+) (hI : ∀ k ∈ I, (k : ℕ) * (L : ℕ) ≤ m * (L : ℕ)) :
    walkPinningChangeWeight hd L K γ hγ hγ1 s I hI =
      ∏ i : Fin m, if (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+) ∈ I then
        (if K < walkPinningBlockQuadraticForm hd L
          (fun j => s (finProdFinEquiv (i, j))) 1 (by simp)
          then walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1) else 1 := by
  let f (k : I) : ℝ :=
    if K < walkPinningBlockQuadraticForm hd L s k.val (hI k.val k.property)
      then walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1
  have hI' : ∀ k ∈ I, (k : ℕ) ≤ m := fun k hk => Nat.le_of_mul_le_mul_right (hI k hk) L.property
  change (∏ k : I, f k) = _
  calc
    _ = ∏ i : Fin m, if hi : (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+) ∈ I then
        f ⟨⟨i.val + 1, Nat.succ_pos _⟩, hi⟩ else 1 := prod_selected_positive_blocks I hI' f
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+) ∈ I
      · rw [dite_eq_left hi, ite_eq_left hi]
        change (if K < walkPinningBlockQuadraticForm hd L s _ _
          then walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1) = _
        exact congrArg (fun a : ℝ => if K < a then walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1)
          (walkPinningBlockQuadraticForm_eq_indexed_block hd L s i)
      · rw [dite_eq_right hi, ite_eq_right hi]

/-- The full finite-block change-of-measure cost is at most two per selected block. -/
theorem average_inverse_change_weight_le_two_pow_card {d m : ℕ} (hd : 0 < d)
    (L : ℕ+) (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (I : Finset ℕ+)
    (hI : ∀ k ∈ I, (k : ℕ) * (L : ℕ) ≤ m * (L : ℕ)) :
    (∑ s : WalkSteps d (m * (L : ℕ)),
      (walkPinningChangeWeight hd L K γ hγ hγ1 s I hI) ^ (-γ / (1 - γ))) /
        (2 * (d : ℝ)) ^ (m * (L : ℕ)) ≤ (2 : ℝ) ^ I.card := by
  let H (i : Fin m) (u : WalkSteps d (L : ℕ)) : ℝ :=
    if (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+) ∈ I then
      (if K < walkPinningBlockQuadraticForm hd L u 1 (by simp)
        then walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1) ^ (-γ / (1 - γ)) else 1
  have hH (i : Fin m) (u : WalkSteps d (L : ℕ)) : 0 ≤ H i u :=
    ite_nonneg (Real.rpow_nonneg
      (ite_nonneg (walkPinningChangeEpsilon_nonneg hd L K γ hγ hγ1) zero_le_one) _) zero_le_one
  have hpoint (s : WalkSteps d (m * (L : ℕ))) :
      (walkPinningChangeWeight hd L K γ hγ hγ1 s I hI) ^ (-γ / (1 - γ)) =
        ∏ i : Fin m, H i (fun j => s (finProdFinEquiv (i, j))) := by
    rw [walkPinningChangeWeight_eq_block_product hd L K γ hγ hγ1 s I hI]
    rw [← Real.finsetProd_rpow]
    · apply Finset.prod_congr rfl
      intro i _
      by_cases hi : (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+) ∈ I
      · simp only [H, hi, ite_true]
      · simp only [H, hi, ite_false, Real.one_rpow]
    · intro i _
      exact ite_nonneg
        (ite_nonneg (walkPinningChangeEpsilon_nonneg hd L K γ hγ hγ1) zero_le_one) zero_le_one
  have hD : (2 * (d : ℝ)) ^ (L : ℕ) ≠ 0 := pow_ne_zero _ (by positivity)
  have hI' : ∀ k ∈ I, (k : ℕ) ≤ m := fun k hk => Nat.le_of_mul_le_mul_right (hI k hk) L.property
  calc
    _ = ∏ i : Fin m, (∑ u : WalkSteps d (L : ℕ), H i u) / (2 * (d : ℝ)) ^ (L : ℕ) := by
      rw [Finset.sum_congr rfl (fun s _ => hpoint s)]
      exact average_walk_block_product hd H
    _ ≤ ∏ i : Fin m, if (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+) ∈ I then (2 : ℝ) else 1 := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact div_nonneg (Finset.sum_nonneg (fun u _ => hH i u)) (pow_nonneg (by positivity) _)
      · intro i _
        by_cases hi : (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+) ∈ I
        · simp only [H, hi, ite_true]
          exact average_first_block_inverse_change_weight_le_two hd L K γ hγ hγ1
        · simp only [H, hi, ite_false, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one, card_walkSteps, div_self hD]
          exact le_refl 1
    _ = _ := by
      have he := (prod_selected_positive_blocks I hI' (fun _ => (2 : ℝ))).symm
      simpa only [dite_eq_ite, Finset.prod_const, Finset.card_univ, Fintype.card_coe] using he

/-- The source fractional-moment estimate with its actual change weight and proved cost. -/
theorem average_coarse_fractional_moment_le_changed_average {d m : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) {z γ : ℝ} (hz : 0 ≤ z) (hγ : 0 < γ) (hγ1 : γ < 1)
    (L : ℕ+) (K : ℝ) (I : Finset ℕ+)
    (hI : ∀ k ∈ I, (k : ℕ) * (L : ℕ) ≤ m * (L : ℕ)) :
    (∑ s : WalkSteps d (m * (L : ℕ)), (walkPinningCoarsePartitionFunction hd hd3 z L s I) ^ γ) /
      (2 * (d : ℝ)) ^ (m * (L : ℕ)) ≤
        (2 : ℝ) ^ I.card *
          ((∑ s : WalkSteps d (m * (L : ℕ)),
            walkPinningChangeWeight hd L K γ hγ hγ1 s I hI *
              walkPinningCoarsePartitionFunction hd hd3 z L s I) /
            (2 * (d : ℝ)) ^ (m * (L : ℕ))) ^ γ := by
  let F (s : WalkSteps d (m * (L : ℕ))) : ℝ := walkPinningCoarsePartitionFunction hd hd3 z L s I
  let g (s : WalkSteps d (m * (L : ℕ))) : ℝ := walkPinningChangeWeight hd L K γ hγ hγ1 s I hI
  let A : ℝ := (∑ s : WalkSteps d (m * (L : ℕ)), g s * F s) / (2 * (d : ℝ)) ^ (m * (L : ℕ))
  let B : ℝ := (∑ s : WalkSteps d (m * (L : ℕ)), (g s) ^ (-γ / (1 - γ))) /
    (2 * (d : ℝ)) ^ (m * (L : ℕ))
  have hF (s : WalkSteps d (m * (L : ℕ))) : 0 ≤ F s :=
    walkPinningCoarsePartitionFunction_nonneg hd hd3 hz L s I
  have hg (s : WalkSteps d (m * (L : ℕ))) : 0 < g s :=
    walkPinningChangeWeight_pos hd L K γ hγ hγ1 s I hI
  have hA : 0 ≤ A := div_nonneg
    (Finset.sum_nonneg (fun s _ => mul_nonneg (hg s).le (hF s))) (pow_nonneg (by positivity) _)
  have hB : 0 ≤ B := div_nonneg
    (Finset.sum_nonneg (fun s _ => Real.rpow_nonneg (hg s).le _)) (pow_nonneg (by positivity) _)
  have hcost : B ≤ (2 : ℝ) ^ I.card := average_inverse_change_weight_le_two_pow_card hd L K γ hγ hγ1 I hI
  calc
    _ ≤ B ^ (1 - γ) * A ^ γ := average_walk_fractional_moment_le_change_weight hd F g hF hg hγ hγ1
    _ ≤ ((2 : ℝ) ^ I.card) ^ (1 - γ) * A ^ γ :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hB hcost (sub_pos.mpr hγ1).le)
        (Real.rpow_nonneg hA γ)
    _ ≤ (2 : ℝ) ^ I.card * A ^ γ :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (one_le_pow₀ (by norm_num)) (by linarith only [hγ]))
        (Real.rpow_nonneg hA γ)

end
end LeanPractice.PathOverlap.Internal
