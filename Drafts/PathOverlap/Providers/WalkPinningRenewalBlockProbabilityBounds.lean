module

public import Drafts.PathOverlap.Providers.WalkPinningCoarseAnnealedIdentity
import LeanPractice.PathOverlap.WalkPinningRenewal
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal
public section

/-- All terminal chain weights on one fixed finite physical-time carrier. -/
@[expose] noncomputable def finiteRenewalMass {N : ℕ} (K : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
    if A.sup (fun j => j.val) = n then renewalChainWeight K A else 0

theorem renewalChainWeight_nonneg {N : ℕ} (K : ℕ → ℝ)
    (hK : ∀ n, 0 < n → 0 ≤ K n) (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    0 ≤ renewalChainWeight K A := by
  unfold renewalChainWeight
  exact Finset.prod_nonneg (fun k _ => hK _ (Nat.sub_pos_of_lt (walkPinningPreviousMarkedTime_lt A k)))

theorem sup_selected_times_eq_zero_iff {N : ℕ} (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
    A.sup (fun j => j.val) = 0 ↔ A = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hj0 : j.val ≤ 0 := h ▸ Finset.le_sup (f := fun j => j.val) hj
    have hj1 := (Finset.mem_Icc.mp j.property).1
    omega
  · rintro rfl
    rfl

theorem finiteRenewalMass_zero {N : ℕ} (K : ℕ → ℝ) : finiteRenewalMass (N := N) K 0 = 1 := by
  unfold finiteRenewalMass
  simp_rw [sup_selected_times_eq_zero_iff]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, renewalChainWeight_empty]

theorem mem_of_sup_selected_times_eq {N : ℕ}
    (k : ↥(Finset.Icc (1 : ℕ) N)) (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (h : A.sup (fun j => j.val) = k.val) : k ∈ A := by
  have hne : A.Nonempty := by
    by_contra hne
    have hz : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hk := (Finset.mem_Icc.mp k.property).1
    simp only [hz, Finset.sup_empty, bot_eq_zero] at h
    omega
  obtain ⟨j, hj, hval⟩ := Finset.sup_mem_of_nonempty (f := fun j => j.val) hne
  have he : j = k := Subtype.ext (hval.trans h)
  exact he ▸ hj

theorem sup_erase_selected_time_lt {N : ℕ}
    (k : ↥(Finset.Icc (1 : ℕ) N)) (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (h : A.sup (fun j => j.val) = k.val) :
    (A.erase k).sup (fun j => j.val) < k.val := by
  apply (Finset.sup_lt_iff (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1)).2
  intro j hj
  have hmem := (Finset.mem_erase.mp hj).2
  have hle : j.val ≤ k.val := h ▸ Finset.le_sup (f := fun j => j.val) hmem
  have hne : j.val ≠ k.val := fun he => (Finset.mem_erase.mp hj).1 (Subtype.ext he)
  omega

/-- Removing the terminal mark is a bijection with the strictly earlier chains. -/
theorem finiteRenewalMass_eq_earlier_sum {N n : ℕ} (K : ℕ → ℝ)
    (hn : 0 < n) (hnN : n ≤ N) :
    finiteRenewalMass (N := N) K n =
      ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
        if A.sup (fun j => j.val) < n then
          K (n - A.sup (fun j => j.val)) * renewalChainWeight K A else 0 := by
  let k : ↥(Finset.Icc (1 : ℕ) N) := ⟨n, Finset.mem_Icc.mpr ⟨hn, hnN⟩⟩
  have he : (∑ A ∈ (Finset.univ : Finset (Finset ↥(Finset.Icc (1 : ℕ) N))).filter
        (fun A => A.sup (fun j => j.val) = n), renewalChainWeight K A) =
      ∑ B ∈ (Finset.univ : Finset (Finset ↥(Finset.Icc (1 : ℕ) N))).filter
        (fun B => B.sup (fun j => j.val) < n),
        K (n - B.sup (fun j => j.val)) * renewalChainWeight K B := by
    apply Finset.sum_bij (fun A _ => A.erase k)
    · intro A hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sup_erase_selected_time_lt k A (Finset.mem_filter.mp hA).2⟩
    · intro A hA B hB he
      have hka := mem_of_sup_selected_times_eq k A (Finset.mem_filter.mp hA).2
      have hkb := mem_of_sup_selected_times_eq k B (Finset.mem_filter.mp hB).2
      calc
        A = insert k (A.erase k) := (Finset.insert_erase hka).symm
        _ = insert k (B.erase k) := congrArg (insert k) he
        _ = B := Finset.insert_erase hkb
    · intro B hB
      have hsup : B.sup (fun j => j.val) < n := (Finset.mem_filter.mp hB).2
      have hk : k ∉ B := by
        intro hk
        have he : n ≤ B.sup (fun j => j.val) := Finset.le_sup (f := fun j => j.val) hk
        omega
      refine ⟨insert k B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.erase_insert hk⟩
      rw [Finset.sup_insert]
      exact max_eq_left hsup.le
    · intro A hA
      have hsup : A.sup (fun j => j.val) = n := (Finset.mem_filter.mp hA).2
      have hka := mem_of_sup_selected_times_eq k A hsup
      have herase := sup_erase_selected_time_lt k A hsup
      calc
        renewalChainWeight K A = renewalChainWeight K (insert k (A.erase k)) :=
          congrArg (renewalChainWeight K) (Finset.insert_erase hka).symm
        _ = _ := renewalChainWeight_insert_largest K (A.erase k) k (fun j hj =>
          lt_of_le_of_lt (Finset.le_sup (f := fun j => j.val) hj) herase)
  simpa only [Finset.sum_filter, finiteRenewalMass] using he

/-- The finite renewal equation is obtained by grouping the penultimate time. -/
theorem finiteRenewalMass_convolution {N n : ℕ} (K : ℕ → ℝ)
    (hn : 0 < n) (hnN : n ≤ N) :
    finiteRenewalMass (N := N) K n =
      ∑ t ∈ Finset.range n, K (n - t) * finiteRenewalMass (N := N) K t := by
  rw [finiteRenewalMass_eq_earlier_sum K hn hnN]
  calc
    _ = ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N), ∑ t ∈ Finset.range n,
        if A.sup (fun j => j.val) = t then K (n - t) * renewalChainWeight K A else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_range]
    _ = ∑ t ∈ Finset.range n, ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
        if A.sup (fun j => j.val) = t then K (n - t) * renewalChainWeight K A else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [finiteRenewalMass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      by_cases h : A.sup (fun j => j.val) = t <;> simp only [h, ite_true, ite_false, mul_zero]

/-- A normalized nonnegative gap law gives terminal mass at most one. -/
theorem finiteRenewalMass_le_one {N : ℕ} (K : ℕ → ℝ)
    (hK : ∀ n, 0 < n → 0 ≤ K n)
    (hrow : ∀ n, (∑ t ∈ Finset.range n, K (n - t)) ≤ 1) :
    ∀ n, n ≤ N → finiteRenewalMass (N := N) K n ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnN
    by_cases hn : n = 0
    · subst n
      rw [finiteRenewalMass_zero]
    · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
      rw [finiteRenewalMass_convolution K hn0 hnN]
      calc
        _ ≤ ∑ t ∈ Finset.range n, K (n - t) * 1 := by
          apply Finset.sum_le_sum
          intro t ht
          have htn := Finset.mem_range.mp ht
          exact mul_le_mul_of_nonneg_left (ih t htn (htn.le.trans hnN))
            (hK _ (Nat.sub_pos_of_lt htn))
        _ = ∑ t ∈ Finset.range n, K (n - t) := by simp only [mul_one]
        _ ≤ 1 := hrow n

/-- The finite row bound is supplied by the already proved total inter-arrival mass. -/
theorem actual_renewal_row_sum_le_one {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) (n : ℕ) :
    (∑ t ∈ Finset.range n, walkCollisionProbability hd (n - t) /
      (walkCollisionGreenFunction hd).toReal) ≤ 1 := by
  let f (t : Fin n) : ℕ+ := ⟨n - t.val, Nat.sub_pos_of_lt t.isLt⟩
  have hinj : Function.Injective f := by
    intro a b he
    apply Fin.ext
    have h := congrArg (fun r : ℕ+ => r.val) he
    have ha := a.isLt
    have hb := b.isLt
    change n - a.val = n - b.val at h
    omega
  have he : (∑ t : Fin n, walkCollisionProbability hd (n - t.val) /
      (walkCollisionGreenFunction hd).toReal) =
      ∑ r ∈ (Finset.univ : Finset (Fin n)).image f, walkPinningRenewalKernel hd hd3 r := by
    rw [Finset.sum_image]
    · rfl
    · exact fun a _ b _ h => hinj h
  rw [← Fin.sum_univ_eq_sum_range, he, ← tsum_walkPinningRenewalKernel hd hd3]
  exact (walkPinningRenewalKernel_summable hd hd3).sum_le_tsum _ (fun r _ => (walkPinningRenewalKernel_pos hd hd3 r).le)

theorem walk_pinning_renewal_block_probability_bounds : (
∀ (d : ℕ) (hd : 0 < d) (hd3 : 3 ≤ d) (N : ℕ) (L : ℕ+) (I : Finset ℕ+),
  0 ≤ walkPinningRenewalBlockProbability hd hd3 N L I ∧
    walkPinningRenewalBlockProbability hd hd3 N L I ≤ 1
) := by
  intro d hd hd3 N L I
  let K (n : ℕ) : ℝ := walkCollisionProbability hd n / (walkCollisionGreenFunction hd).toReal
  have hK (n : ℕ) (hn : 0 < n) : 0 ≤ K n :=
    div_nonneg (walkCollisionProbability_pos hd (⟨n, hn⟩ : ℕ+)).le ENNReal.toReal_nonneg
  have hw (A : Finset ↥(Finset.Icc (1 : ℕ) N)) : 0 ≤ renewalChainWeight K A := renewalChainWeight_nonneg K hK A
  constructor
  · unfold walkPinningRenewalBlockProbability
    apply Finset.sum_nonneg
    intro A _
    by_cases h : A.sup (fun j => j.val) = N ∧ walkPinningVisitedBlocks L A = I
    · rw [ite_eq_left h]
      exact hw A
    · rw [ite_eq_right h]
  · calc
      _ ≤ finiteRenewalMass K N := by
        unfold walkPinningRenewalBlockProbability finiteRenewalMass
        apply Finset.sum_le_sum
        intro A _
        by_cases h : A.sup (fun j => j.val) = N
        · simp only [h, true_and, ite_true]
          by_cases hb : walkPinningVisitedBlocks L A = I
          · rw [ite_eq_left hb]
            exact le_rfl
          · rw [ite_eq_right hb]
            exact hw A
        · simp only [h, false_and, ite_false]
          exact le_rfl
      _ ≤ 1 := finiteRenewalMass_le_one K hK (actual_renewal_row_sum_le_one hd hd3) N le_rfl

end
end LeanPractice.PathOverlap.Providers
