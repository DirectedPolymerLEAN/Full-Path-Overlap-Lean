module

public import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-! Physical-time walk concatenation and finite partition identities. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal

@[expose] public section

def shiftIndex {d : ℕ} (M : ℕ) (x : LatticeSite d)
    (j : ℕ+ × LatticeSite d) : ℕ+ × LatticeSite d :=
  (⟨M + j.1.val, Nat.add_pos_right M j.1.property⟩, x + j.2)

theorem shiftIndex_injective {d : ℕ} (M : ℕ) (x : LatticeSite d) :
    Function.Injective (shiftIndex M x) := by
  intro j k h
  apply Prod.ext
  · apply Subtype.ext
    exact Nat.add_left_cancel (congrArg (fun v : ℕ+ × LatticeSite d => v.1.val) h)
  · exact add_left_cancel (congrArg (fun v : ℕ+ × LatticeSite d => v.2) h)

def timeIndexEquiv (N : ℕ) : Fin N ≃ ↥(Finset.Icc (1 : ℕ) N) where
  toFun k := ⟨k.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun k := ⟨k.val - 1, by have h := Finset.mem_Icc.mp k.property; omega⟩
  left_inv k := Fin.ext (Nat.add_sub_cancel k.val 1)
  right_inv k := Subtype.ext (Nat.sub_add_cancel (Finset.mem_Icc.mp k.property).1)

theorem polymerPathWeight_eq_fin {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) :
    polymerPathWeight hd β η s =
      Real.exp ((β : ℝ) * ∑ k : Fin N,
        η ((⟨k.val + 1, by omega⟩ : ℕ+),
          walkPositionAt hd s (k.val + 1) (by omega))) := by
  apply congrArg (fun a : ℝ => Real.exp ((β : ℝ) * a))
  exact ((timeIndexEquiv N).sum_comp (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
    η ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
      walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))).symm

theorem walkPositionAt_append_left {d M N : ℕ} (hd : 0 < d)
    (s : WalkSteps d M) (t : WalkSteps d N) (k : ℕ) (hk : k ≤ M) :
    walkPositionAt hd (Fin.append s t) k (by omega) = walkPositionAt hd s k hk := by
  funext i
  unfold walkPositionAt
  rw [Fin.sum_univ_add (a := M) (b := N)]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right]
  have htail (j : Fin N) : ¬ M + j.val < k := by omega
  simp only [htail, false_and, ite_false, Finset.sum_const_zero, add_zero]

theorem walkPositionAt_append_right {d M N : ℕ} (hd : 0 < d)
    (s : WalkSteps d M) (t : WalkSteps d N) (k : ℕ) (hk : k ≤ N) :
    walkPositionAt hd (Fin.append s t) (M + k) (by omega) =
      walkPositionAt hd s M le_rfl + walkPositionAt hd t k hk := by
  funext i
  change (∑ j : Fin (M + N),
    if j.val < M + k ∧ ((Fin.append s t) j).1 = i then
      (if ((Fin.append s t) j).2 then (1 : ℤ) else -1) else 0) =
    (∑ j : Fin M, if j.val < M ∧ (s j).1 = i then
      (if (s j).2 then (1 : ℤ) else -1) else 0) +
    ∑ j : Fin N, if j.val < k ∧ (t j).1 = i then
      (if (t j).2 then (1 : ℤ) else -1) else 0
  rw [Fin.sum_univ_add (a := M) (b := N)]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right,
    Nat.add_lt_add_iff_left]
  have hhead (j : Fin M) : j.val < M + k := by omega
  simp only [hhead, Fin.is_lt, true_and]

theorem polymerPathWeight_append {d M N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d M) (t : WalkSteps d N) :
    polymerPathWeight hd β η (Fin.append s t) =
      polymerPathWeight hd β η s *
        polymerPathWeight hd β (η ∘ shiftIndex M (walkPositionAt hd s M le_rfl)) t := by
  let F (k : Fin (M + N)) := η
    ((⟨k.val + 1, by omega⟩ : ℕ+),
      walkPositionAt hd (Fin.append s t) (k.val + 1) (by omega))
  let G (k : Fin M) := η
    ((⟨k.val + 1, by omega⟩ : ℕ+), walkPositionAt hd s (k.val + 1) (by omega))
  let H (k : Fin N) := (η ∘ shiftIndex M (walkPositionAt hd s M le_rfl))
    ((⟨k.val + 1, by omega⟩ : ℕ+), walkPositionAt hd t (k.val + 1) (by omega))
  have hleft (k : Fin M) : F (Fin.castAdd N k) = G k := by
    dsimp only [F, G, Fin.val_castAdd]
    rw [walkPositionAt_append_left hd s t (k.val + 1) (by omega)]
  have hright (k : Fin N) : F (Fin.natAdd M k) = H k := by
    dsimp only [F, H, Fin.val_natAdd, Function.comp_apply, shiftIndex]
    have hpos := walkPositionAt_append_right hd s t (k.val + 1) (by omega)
    have htime : M + k.val + 1 = M + (k.val + 1) := Nat.add_assoc _ _ _
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      exact htime
    · exact hpos
  have hsum : (∑ k, F k) = (∑ k, G k) + ∑ k, H k := by
    rw [Fin.sum_univ_add (a := M) (b := N)]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun k _ => hleft k))
      (Finset.sum_congr rfl (fun k _ => hright k))
  calc
    _ = Real.exp ((β : ℝ) * ∑ k, F k) := polymerPathWeight_eq_fin hd β η _
    _ = Real.exp ((β : ℝ) * ((∑ k, G k) + ∑ k, H k)) :=
      congrArg (fun a : ℝ => Real.exp ((β : ℝ) * a)) hsum
    _ = Real.exp ((β : ℝ) * ∑ k, G k) * Real.exp ((β : ℝ) * ∑ k, H k) := by
      rw [mul_add, Real.exp_add]
    _ = _ := congrArg₂ (· * ·) (polymerPathWeight_eq_fin hd β η s).symm
      (polymerPathWeight_eq_fin hd β (η ∘ shiftIndex M (walkPositionAt hd s M le_rfl)) t).symm

theorem partitionFunction_append {d M N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) :
    partitionFunction hd β η (M + N) =
      (∑ s : WalkSteps d M, polymerPathWeight hd β η s *
        partitionFunction hd β (η ∘ shiftIndex M (walkPositionAt hd s M le_rfl)) N) /
        (2 * (d : ℝ)) ^ M := by
  let e : WalkSteps d M × WalkSteps d N ≃ WalkSteps d (M + N) := Fin.appendEquiv M N
  have hsum : (∑ u : WalkSteps d (M + N), polymerPathWeight hd β η u) =
      ∑ s : WalkSteps d M, ∑ t : WalkSteps d N,
        polymerPathWeight hd β η s *
          polymerPathWeight hd β (η ∘ shiftIndex M (walkPositionAt hd s M le_rfl)) t := by
    calc
      _ = ∑ p : WalkSteps d M × WalkSteps d N, polymerPathWeight hd β η (e p) :=
        (e.sum_comp _).symm
      _ = ∑ s : WalkSteps d M, ∑ t : WalkSteps d N,
          polymerPathWeight hd β η (Fin.append s t) := Fintype.sum_prod_type _
      _ = _ := Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun t _ => polymerPathWeight_append hd β η s t
  change (∑ u : WalkSteps d (M + N), polymerPathWeight hd β η u) /
    (2 * (d : ℝ)) ^ (M + N) = _
  rw [hsum, pow_add]
  simp_rw [← Finset.mul_sum]
  change (∑ s : WalkSteps d M, polymerPathWeight hd β η s *
    ∑ t : WalkSteps d N, polymerPathWeight hd β
      (η ∘ shiftIndex M (walkPositionAt hd s M le_rfl)) t) /
      ((2 * (d : ℝ)) ^ M * (2 * (d : ℝ)) ^ N) =
    (∑ s : WalkSteps d M, polymerPathWeight hd β η s *
      ((∑ t : WalkSteps d N, polymerPathWeight hd β
        (η ∘ shiftIndex M (walkPositionAt hd s M le_rfl)) t) /
        (2 * (d : ℝ)) ^ N)) / (2 * (d : ℝ)) ^ M
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  rw [div_div, mul_comm ((2 * (d : ℝ)) ^ N)]

theorem partitionFunction_as_weighted_future {d M N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) :
    partitionFunction hd β η (M + N) =
      partitionFunction hd β η M *
        ∑ s : WalkSteps d M, polymerPathProbability hd β η M s *
          partitionFunction hd β (η ∘ shiftIndex M (walkPositionAt hd s M le_rfl)) N := by
  rw [partitionFunction_append]
  change _ = ((∑ s : WalkSteps d M, polymerPathWeight hd β η s) / (2 * (d : ℝ)) ^ M) *
    ∑ s : WalkSteps d M, (polymerPathWeight hd β η s /
      (∑ t : WalkSteps d M, polymerPathWeight hd β η t)) *
      partitionFunction hd β (η ∘ shiftIndex M (walkPositionAt hd s M le_rfl)) N
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  have ha := (sum_polymerPathWeight_pos (N := M) hd β η).ne'
  field_simp

theorem log_partitionFunction_append_ge {d M N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) :
    Real.log (partitionFunction hd β η M) +
      (∑ s : WalkSteps d M, polymerPathProbability hd β η M s *
        Real.log (partitionFunction hd β (η ∘ shiftIndex M (walkPositionAt hd s M le_rfl)) N)) ≤
      Real.log (partitionFunction hd β η (M + N)) := by
  let : NeZero d := ⟨hd.ne'⟩
  let Q (s : WalkSteps d M) := polymerPathProbability hd β η M s
  let Z (s : WalkSteps d M) :=
    partitionFunction hd β (η ∘ shiftIndex M (walkPositionAt hd s M le_rfl)) N
  have hQ (s : WalkSteps d M) : 0 < Q s := polymerPathProbability_pos hd β η s
  have hZ (s : WalkSteps d M) : 0 < Z s := partitionFunction_pos hd β _ N
  have hsum : (∑ s, Q s) = 1 := sum_polymerPathProbability hd β η M
  have hpos : 0 < ∑ s, Q s * Z s :=
    Finset.sum_pos (fun s _ => mul_pos (hQ s) (hZ s)) Finset.univ_nonempty
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := Q) (p := Z) (fun s _ => (hQ s).le) hsum (fun s _ => hZ s)
  change _ ≤ Real.log (partitionFunction hd β η (M + N))
  rw [partitionFunction_as_weighted_future,
    Real.log_mul (partitionFunction_pos hd β η M).ne' hpos.ne']
  exact add_le_add le_rfl (by simpa only [smul_eq_mul] using hj)

end
end LeanPractice.PathOverlap.Internal
