module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingChains

/-! Split a literal terminal chain into its last mark before a positive cut
and its first mark on or after that cut. Both extreme flanks may be empty. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
open RenewalComparison
public section

theorem sum_terminal_filter_enlarge (i M : ℕ) (hiM : i ≤ M)
    (f : Finset ℕ → ℝ) :
    (∑ A ∈ (Finset.Icc 1 i).powerset, if A.sup id = i then f A else 0) =
      ∑ A ∈ (Finset.Icc 1 M).powerset, if A.sup id = i then f A else 0 := by
  apply Finset.sum_subset
  · intro A hA
    apply Finset.mem_powerset.mpr
    intro k hk
    have hki := Finset.mem_Icc.mp ((Finset.mem_powerset.mp hA) hk)
    exact Finset.mem_Icc.mpr ⟨hki.1, hki.2.trans hiM⟩
  · intro A hA hnot
    apply ite_eq_right
    intro hs
    apply hnot
    apply Finset.mem_powerset.mpr
    intro k hk
    have hkM := Finset.mem_Icc.mp ((Finset.mem_powerset.mp hA) hk)
    refine Finset.mem_Icc.mpr ⟨hkM.1, ?_⟩
    exact (Finset.le_sup (f := id) hk).trans_eq hs

theorem sum_powerset_by_last (L : ℕ+) (f : Finset ℕ → ℝ) (g : ℕ → ℝ) :
    (∑ A ∈ (Finset.Icc 1 (L.val - 1)).powerset, f A * g (A.sup id)) =
      ∑ i ∈ Finset.range L.val,
        (∑ A ∈ (Finset.Icc 1 i).powerset, if A.sup id = i then f A else 0) * g i := by
  calc
    _ = ∑ A ∈ (Finset.Icc 1 (L.val - 1)).powerset,
        ∑ i ∈ Finset.range L.val, (if A.sup id = i then f A else 0) * g i := by
      apply Finset.sum_congr rfl
      intro A hA
      have hs : A.sup id < L.val := by
        apply (Finset.sup_lt_iff L.pos).mpr
        intro k hk
        change k < L.val
        have hkL := Finset.mem_Icc.mp ((Finset.mem_powerset.mp hA) hk)
        omega
      rw [Finset.sum_eq_single (A.sup id)]
      · simp only [ite_true]
      · intro i _ hi
        rw [ite_eq_right (Ne.symm hi), zero_mul]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hs))
    _ = ∑ i ∈ Finset.range L.val,
        ∑ A ∈ (Finset.Icc 1 (L.val - 1)).powerset,
          (if A.sup id = i then f A else 0) * g i := Finset.sum_comm
    _ = ∑ i ∈ Finset.range L.val,
        (∑ A ∈ (Finset.Icc 1 (L.val - 1)).powerset,
          if A.sup id = i then f A else 0) * g i := by
      simp_rw [Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hiL : i ≤ L.val - 1 := by have := Finset.mem_range.mp hi; omega
      rw [sum_terminal_filter_enlarge i (L.val - 1) hiL f]

theorem finiteTerminalChainSum_cut (w : ℕ → ℕ → ℝ) (L : ℕ+) (N : ℕ)
    (hLN : L.val ≤ N) :
    finiteTerminalChainSum w 0 (Finset.Icc 1 (N - 1)) N =
      ∑ i ∈ Finset.range L.val, finiteConstrainedChainSum w i *
        finiteTerminalChainSum w i (Finset.Icc L.val (N - 1)) N := by
  let S : Finset ℕ := Finset.Icc 1 (L.val - 1)
  let T : Finset ℕ := Finset.Icc L.val (N - 1)
  have hSN : ∀ b ∈ S, b < L.val := by
    intro b hb
    have h := Finset.mem_Icc.mp hb
    have hL := L.pos
    omega
  have hT : ∀ c ∈ T, L.val ≤ c := fun c hc => (Finset.mem_Icc.mp hc).1
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr (fun k hkS hkT =>
    (not_lt.mpr (hT k hkT)) (hSN k hkS))
  have hunion : S ∪ T = Finset.Icc 1 (N - 1) := by
    ext k
    dsimp only [S, T]
    simp only [Finset.mem_union, Finset.mem_Icc]
    have hL := L.pos
    omega
  calc
    _ = ∑ A ∈ (S ∪ T).powerset, finiteChainWeight w 0 (insert N A) := by
      rw [hunion]
      rfl
    _ = ∑ B ∈ S.powerset, ∑ C ∈ T.powerset,
        finiteChainWeight w 0 (insert N (B ∪ C)) :=
      sum_powerset_union S T hdisj _
    _ = ∑ B ∈ S.powerset,
        finiteChainWeight w 0 B * finiteTerminalChainSum w (B.sup id) T N := by
      apply Finset.sum_congr rfl
      intro B hB
      change _ = finiteChainWeight w 0 B *
        ∑ C ∈ T.powerset, finiteChainWeight w (B.sup id) (insert N C)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro C hC
      have horder : ∀ b ∈ B, ∀ c ∈ insert N C, b < c := by
        intro b hb c hc
        have hbL := hSN b ((Finset.mem_powerset.mp hB) hb)
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hbL.trans_le hLN
        · exact hbL.trans_le (hT c ((Finset.mem_powerset.mp hC) hc))
      have hset : insert N (B ∪ C) = B ∪ insert N C := by
        ext k
        simp only [Finset.mem_insert, Finset.mem_union, or_left_comm]
      rw [hset, finiteChainWeight_union w 0 B (insert N C) horder, Nat.zero_max]
    _ = _ := sum_powerset_by_last L (finiteChainWeight w 0)
      (fun i => finiteTerminalChainSum w i T N)

theorem finiteConstrainedChainSum_straddling (w : ℕ → ℕ → ℝ) (L : ℕ+) (N : ℕ)
    (hLN : L.val ≤ N) :
    finiteConstrainedChainSum w N =
      ∑ i ∈ Finset.range L.val, finiteConstrainedChainSum w i *
        (w i N + ∑ k ∈ Finset.Icc L.val (N - 1),
          w i k * finiteTerminalChainSum w k (Finset.Icc (k + 1) (N - 1)) N) := by
  have hN : 0 < N := L.pos.trans_le hLN
  rw [finiteConstrainedChainSum_eq_terminal w N hN,
    finiteTerminalChainSum_cut w L N hLN]
  apply Finset.sum_congr rfl
  intro i hi
  apply congrArg (fun x : ℝ => finiteConstrainedChainSum w i * x)
  have hiL : i < L.val := Finset.mem_range.mp hi
  have hSN : ∀ k ∈ Finset.Icc L.val (N - 1), k < N := by
    intro k hk
    have h := Finset.mem_Icc.mp hk
    omega
  have hiS : ∀ k ∈ Finset.Icc L.val (N - 1), i < k := by
    intro k hk
    exact hiL.trans_le (Finset.mem_Icc.mp hk).1
  rw [finiteTerminalChainSum_eq_first_row w i N _ hSN hiS]
  apply congrArg (fun x : ℝ => w i N + x)
  apply Finset.sum_congr rfl
  intro k hk
  have hfilter : (Finset.Icc L.val (N - 1)).filter (fun j => k < j) =
      Finset.Icc (k + 1) (N - 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hkL := (Finset.mem_Icc.mp hk).1
    omega
  rw [hfilter]

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
