module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingCut

/-! Translating a finite chain changes only the physical time labels.
The initial state of a relative suffix is its actual cut time, including
when its chain has no interior marks. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
open RenewalComparison
public section

theorem max_sup_map_add (c i : ℕ) (A : Finset ℕ) :
    max (c + i) ((A.map (addLeftEmbedding c)).sup id) = c + max i (A.sup id) := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.map_empty, Finset.sup_empty, bot_eq_zero, Nat.max_zero]
  | @insert a A ha ih =>
    simp only [Finset.map_insert, Finset.sup_insert, addLeftEmbedding_apply, id_eq]
    omega

theorem finiteChainWeight_add (w : ℕ → ℕ → ℝ) (c i : ℕ) (A : Finset ℕ) :
    finiteChainWeight w (c + i) (A.map (addLeftEmbedding c)) =
      finiteChainWeight (fun a b => w (c + a) (c + b)) i A := by
  unfold finiteChainWeight
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro k _
  rw [Finset.filter_map]
  simp only [Function.comp_def, addLeftEmbedding_apply, Nat.add_lt_add_iff_left]
  rw [max_sup_map_add]

theorem sum_powerset_map (S : Finset ℕ) (e : ℕ ↪ ℕ) (f : Finset ℕ → ℝ) :
    (∑ B ∈ (S.map e).powerset, f B) = ∑ A ∈ S.powerset, f (A.map e) := by
  simp only [Finset.map_eq_image]
  rw [Finset.powerset_image, Finset.sum_image]
  intro A _ B _ he
  exact Finset.image_injective e.injective he

theorem finiteTerminalChainSum_add (w : ℕ → ℕ → ℝ) (c i N : ℕ) (S : Finset ℕ) :
    finiteTerminalChainSum w (c + i) (S.map (addLeftEmbedding c)) (c + N) =
      finiteTerminalChainSum (fun a b => w (c + a) (c + b)) i S N := by
  unfold finiteTerminalChainSum
  rw [sum_powerset_map]
  apply Finset.sum_congr rfl
  intro A _
  have he : insert (c + N) (A.map (addLeftEmbedding c)) =
      (insert N A).map (addLeftEmbedding c) := by
    simp only [Finset.map_insert, addLeftEmbedding_apply]
  rw [he, finiteChainWeight_add]

theorem map_internal_interval_add (c n : ℕ) (hn : 0 < n) :
    (Finset.Icc 1 (n - 1)).map (addLeftEmbedding c) =
      Finset.Icc (c + 1) (c + n - 1) := by
  ext k
  simp only [Finset.mem_map, addLeftEmbedding_apply, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro hk
    refine ⟨k - c, ?_, ?_⟩ <;> omega

theorem finiteTerminalChainSum_eq_shifted_constrained (w : ℕ → ℕ → ℝ)
    (k N : ℕ) (hkN : k < N) :
    finiteTerminalChainSum w k (Finset.Icc (k + 1) (N - 1)) N =
      finiteConstrainedChainSum (fun a b => w (k + a) (k + b)) (N - k) := by
  have hn : 0 < N - k := Nat.sub_pos_of_lt hkN
  have hN : k + (N - k) = N := Nat.add_sub_of_le hkN.le
  rw [finiteConstrainedChainSum_eq_terminal _ (N - k) hn]
  have hshift := finiteTerminalChainSum_add w k 0 (N - k)
    (Finset.Icc 1 ((N - k) - 1))
  rw [Nat.add_zero, map_internal_interval_add k (N - k) hn, hN] at hshift
  exact hshift

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
