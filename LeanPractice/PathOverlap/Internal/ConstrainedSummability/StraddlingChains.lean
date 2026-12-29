module

public import LeanPractice.PathOverlap.Internal.RenewalComparison.MarkedChains

/-! Ordinary finite-chain algebra for the constrained straddling identity of
Birkner--Sun (2010), printed428 before equation4.7. These literal finite sums
are implementation objects, not replacement polymer definitions. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
open RenewalComparison
public section

/-- Sum all chains with positive marked times at most N and terminal time N.
At N=0 the single empty chain contributes exactly its empty product1. -/
@[expose] noncomputable def finiteConstrainedChainSum (w : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ A ∈ (Finset.Icc 1 N).powerset,
    if A.sup id = N then finiteChainWeight w 0 A else 0

@[simp] theorem finiteChainWeight_empty (w : ℕ → ℕ → ℝ) (i : ℕ) :
    finiteChainWeight w i ∅ = 1 := by
  simp only [finiteChainWeight, Finset.prod_empty]

@[simp] theorem finiteConstrainedChainSum_zero (w : ℕ → ℕ → ℝ) :
    finiteConstrainedChainSum w 0 = 1 := by
  simp only [finiteConstrainedChainSum, Finset.Icc_eq_empty_of_lt (by omega : 0 < (1 : ℕ)),
    Finset.powerset_empty, Finset.sum_singleton, Finset.sup_empty, bot_eq_zero, ite_true,
    finiteChainWeight_empty]

theorem sup_eq_terminal_iff_mem {N : ℕ} (hN : 0 < N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) : A.sup id = N ↔ N ∈ A := by
  constructor
  · intro hs
    have hle : N ≤ A.sup id := hs.ge
    obtain ⟨k, hk, hNk⟩ := (Finset.le_sup_iff hN).mp hle
    have hkN : k ≤ N := (Finset.mem_Icc.mp (hA hk)).2
    have he : k = N := hkN.antisymm hNk
    exact he ▸ hk
  · intro hmem
    apply le_antisymm
    · exact Finset.sup_le (fun k hk => (Finset.mem_Icc.mp (hA hk)).2)
    · exact Finset.le_sup (f := id) hmem

theorem finiteConstrainedChainSum_eq_terminal (w : ℕ → ℕ → ℝ)
    (N : ℕ) (hN : 0 < N) :
    finiteConstrainedChainSum w N =
      finiteTerminalChainSum w 0 (Finset.Icc 1 (N - 1)) N := by
  unfold finiteConstrainedChainSum
  calc
    _ = ∑ A ∈ (Finset.Icc 1 N).powerset,
        if N ∈ A then finiteChainWeight w 0 A else 0 := by
      apply Finset.sum_congr rfl
      intro A hA
      simp only [sup_eq_terminal_iff_mem hN (Finset.mem_powerset.mp hA)]
    _ = ∑ A ∈ ((Finset.Icc 1 N).erase N).powerset,
        finiteChainWeight w 0 (insert N A) :=
      sum_powerset_containing _ N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩) _
    _ = _ := by
      have he : (Finset.Icc 1 N).erase N = Finset.Icc 1 (N - 1) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_Icc]
        omega
      rw [he]
      rfl

theorem sum_powerset_union (S T : Finset ℕ) (hST : Disjoint S T)
    (f : Finset ℕ → ℝ) :
    (∑ A ∈ (S ∪ T).powerset, f A) =
      ∑ B ∈ S.powerset, ∑ C ∈ T.powerset, f (B ∪ C) := by
  symm
  rw [← Finset.sum_product (s := S.powerset) (t := T.powerset)
    (f := fun p : Finset ℕ × Finset ℕ => f (p.1 ∪ p.2))]
  apply Finset.sum_bij (fun p _ => p.1 ∪ p.2)
  · intro p hp
    obtain ⟨hpS, hpT⟩ := Finset.mem_product.mp hp
    apply Finset.mem_powerset.mpr
    intro k hk
    rcases Finset.mem_union.mp hk with hk | hk
    · exact Finset.mem_union_left _ ((Finset.mem_powerset.mp hpS) hk)
    · exact Finset.mem_union_right _ ((Finset.mem_powerset.mp hpT) hk)
  · intro p hp q hq he
    obtain ⟨hpS, hpT⟩ := Finset.mem_product.mp hp
    obtain ⟨hqS, hqT⟩ := Finset.mem_product.mp hq
    have hp1 := Finset.mem_powerset.mp hpS
    have hp2 := Finset.mem_powerset.mp hpT
    have hq1 := Finset.mem_powerset.mp hqS
    have hq2 := Finset.mem_powerset.mp hqT
    apply Prod.ext
    · apply Finset.ext
      intro k
      constructor
      · intro hk
        have hu : k ∈ q.1 ∪ q.2 := he ▸ Finset.mem_union_left p.2 hk
        rcases Finset.mem_union.mp hu with h | h
        · exact h
        · exact False.elim (Finset.disjoint_left.mp hST (hp1 hk) (hq2 h))
      · intro hk
        have hu : k ∈ p.1 ∪ p.2 := he.symm ▸ Finset.mem_union_left q.2 hk
        rcases Finset.mem_union.mp hu with h | h
        · exact h
        · exact False.elim (Finset.disjoint_left.mp hST (hq1 hk) (hp2 h))
    · apply Finset.ext
      intro k
      constructor
      · intro hk
        have hu : k ∈ q.1 ∪ q.2 := he ▸ Finset.mem_union_right p.1 hk
        rcases Finset.mem_union.mp hu with h | h
        · exact False.elim (Finset.disjoint_left.mp hST (hq1 h) (hp2 hk))
        · exact h
      · intro hk
        have hu : k ∈ p.1 ∪ p.2 := he.symm ▸ Finset.mem_union_right q.1 hk
        rcases Finset.mem_union.mp hu with h | h
        · exact False.elim (Finset.disjoint_left.mp hST (hp1 h) (hq2 hk))
        · exact h
  · intro A hA
    refine ⟨(A ∩ S, A ∩ T), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · apply Finset.ext
      intro k
      constructor
      · intro hk
        rcases Finset.mem_union.mp hk with hk | hk
        · exact (Finset.mem_inter.mp hk).1
        · exact (Finset.mem_inter.mp hk).1
      · intro hk
        rcases Finset.mem_union.mp ((Finset.mem_powerset.mp hA) hk) with hS | hT
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hk, hS⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hk, hT⟩)
  · intro p _
    rfl

theorem finiteChainWeight_union (w : ℕ → ℕ → ℝ) (i : ℕ) (A B : Finset ℕ)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    finiteChainWeight w i (A ∪ B) =
      finiteChainWeight w i A * finiteChainWeight w (max i (A.sup id)) B := by
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr
    (fun k hkA hkB => (lt_irrefl k) (hAB k hkA k hkB))
  unfold finiteChainWeight
  rw [Finset.prod_union hdisj]
  apply congrArg₂ (fun x y : ℝ => x * y)
  · apply Finset.prod_congr rfl
    intro k hk
    have hfilter : B.filter (fun j => j < k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun j hj => not_lt.mpr (hAB k hk j hj).le)
    rw [Finset.filter_union, hfilter, Finset.union_empty]
  · apply Finset.prod_congr rfl
    intro k hk
    have hfilter : A.filter (fun j => j < k) = A :=
      Finset.filter_eq_self.mpr (fun j hj => hAB j hj k hk)
    rw [Finset.filter_union, hfilter, Finset.sup_union]
    simp only [max_assoc]

theorem finiteTerminalChainSum_eq_first_row (w : ℕ → ℕ → ℝ) (i N : ℕ)
    (S : Finset ℕ) (hSN : ∀ k ∈ S, k < N) (hiS : ∀ k ∈ S, i < k) :
    finiteTerminalChainSum w i S N = w i N +
      ∑ k ∈ S, w i k * finiteTerminalChainSum w k (S.filter (fun j => k < j)) N := by
  induction S using Finset.induction_on_min generalizing i with
  | empty => simp only [finiteTerminalChainSum_empty, Finset.sum_empty, add_zero]
  | insert a S hmin ih =>
    have ha : a ∉ S := fun h => (lt_irrefl a) (hmin a h)
    have haN : a < N := hSN a (Finset.mem_insert_self _ _)
    have hia : i < a := hiS a (Finset.mem_insert_self _ _)
    have hSN' : ∀ j ∈ S, j < N := fun j hj => hSN j (Finset.mem_insert_of_mem hj)
    have hiS' : ∀ j ∈ S, i < j := fun j hj => hiS j (Finset.mem_insert_of_mem hj)
    have hfiltera : (insert a S).filter (fun j => a < j) = S := by
      rw [Finset.filter_insert]
      simp only [lt_self_iff_false, ite_false]
      exact Finset.filter_eq_self.mpr hmin
    have hsum : (∑ k ∈ insert a S,
        w i k * finiteTerminalChainSum w k ((insert a S).filter (fun j => k < j)) N) =
        w i a * finiteTerminalChainSum w a S N +
          ∑ k ∈ S, w i k * finiteTerminalChainSum w k (S.filter (fun j => k < j)) N := by
      rw [Finset.sum_insert ha, hfiltera]
      apply congrArg (fun x : ℝ => w i a * finiteTerminalChainSum w a S N + x)
      apply Finset.sum_congr rfl
      intro k hk
      have hfilter : (insert a S).filter (fun j => k < j) = S.filter (fun j => k < j) := by
        rw [Finset.filter_insert]
        simp only [not_lt.mpr (hmin k hk).le, ite_false]
      rw [hfilter]
    rw [hsum, finiteTerminalChainSum_insert_min w i a N S hia.le haN hmin,
      ih i hSN' hiS']
    ring

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
