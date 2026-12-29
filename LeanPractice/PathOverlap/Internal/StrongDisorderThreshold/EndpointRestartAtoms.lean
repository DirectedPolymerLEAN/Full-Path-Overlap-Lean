module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Disjointed
import Mathlib.Tactic

/-! Ordered, countable partitions of a first crossing event.

These are ordinary set and measure helpers. Time is ordered before the endpoint
index, so an atom at time `n` depends only on the sets with time at most `n`.
The construction reuses Mathlib's `disjointed` and countable measure additivity.
-/

open MeasureTheory Set
open scoped ENNReal
namespace LeanPractice.PathOverlap.Internal
public section

@[expose] def endpointRestartAtom {α : Type*} (B : ℕ → ℕ → Set α) (n i : ℕ) : Set α :=
  disjointed (fun m => ⋃ r, B m r) n ∩ disjointed (B n) i

theorem mem_endpointRestartAtom {α : Type*} (B : ℕ → ℕ → Set α) (n i : ℕ) (z : α) :
    z ∈ endpointRestartAtom B n i ↔
      z ∈ B n i ∧ (∀ m < n, ∀ r, z ∉ B m r) ∧ (∀ r < i, z ∉ B n r) := by
  simp only [endpointRestartAtom, disjointed_eq_inter_compl, mem_inter_iff,
    mem_iInter, mem_compl_iff, mem_iUnion, not_exists]
  constructor
  · rintro ⟨⟨_, ht⟩, hs, hp⟩
    exact ⟨hs, ht, hp⟩
  · rintro ⟨hs, ht, hp⟩
    exact ⟨⟨⟨i, hs⟩, ht⟩, hs, hp⟩

theorem endpointRestartAtom_subset {α : Type*} (B : ℕ → ℕ → Set α) (n i : ℕ) :
    endpointRestartAtom B n i ⊆ B n i :=
  fun _ h => (mem_endpointRestartAtom B n i _).1 h |>.1

theorem endpointRestartAtom_congr_throughTime {α β : Type*}
    (B : ℕ → ℕ → Set α) (C : ℕ → ℕ → Set β) (n i : ℕ) (z : α) (w : β)
    (h : ∀ m ≤ n, ∀ r, z ∈ B m r ↔ w ∈ C m r) :
    z ∈ endpointRestartAtom B n i ↔ w ∈ endpointRestartAtom C n i := by
  rw [mem_endpointRestartAtom, mem_endpointRestartAtom]
  constructor
  · rintro ⟨hb, ht, hs⟩
    refine ⟨(h n le_rfl i).1 hb, ?_, ?_⟩
    · intro m hm r hr
      exact ht m hm r ((h m (Nat.le_of_lt hm) r).2 hr)
    · intro r hr hc
      exact hs r hr ((h n le_rfl r).2 hc)
  · rintro ⟨hb, ht, hs⟩
    refine ⟨(h n le_rfl i).2 hb, ?_, ?_⟩
    · intro m hm r hr
      exact ht m hm r ((h m (Nat.le_of_lt hm) r).1 hr)
    · intro r hr hc
      exact hs r hr ((h n le_rfl r).1 hc)

theorem measurableSet_endpointRestartAtom {α : Type*} [MeasurableSpace α]
    (B : ℕ → ℕ → Set α) (hm : ∀ n i, MeasurableSet (B n i)) (n i : ℕ) :
    MeasurableSet (endpointRestartAtom B n i) :=
  (MeasurableSet.disjointed (fun m => MeasurableSet.iUnion (fun r => hm m r)) n).inter
    (MeasurableSet.disjointed (hm n) i)

theorem pairwise_disjoint_endpointRestartAtom {α : Type*} (B : ℕ → ℕ → Set α) :
    Pairwise (fun q r : ℕ × ℕ => Disjoint
      (endpointRestartAtom B q.1 q.2) (endpointRestartAtom B r.1 r.2)) := by
  rintro ⟨n, i⟩ ⟨m, j⟩ hne
  by_cases hnm : n = m
  · subst m
    have hij : i ≠ j := by intro hij; exact hne (by subst j; rfl)
    exact ((disjoint_disjointed (B n)) hij).mono inter_subset_right inter_subset_right
  · exact ((disjoint_disjointed (fun m => ⋃ r, B m r)) hnm).mono
      inter_subset_left inter_subset_left

theorem iUnion_endpointRestartAtom {α : Type*} (B : ℕ → ℕ → Set α) :
    (⋃ n, ⋃ i, endpointRestartAtom B n i) = ⋃ n, ⋃ i, B n i := by
  apply Subset.antisymm
  · exact iUnion_mono fun n => iUnion_mono fun i => endpointRestartAtom_subset B n i
  · intro z hz
    have ht : z ∈ ⋃ n, disjointed (fun m => ⋃ r, B m r) n := by
      rwa [iUnion_disjointed]
    obtain ⟨n, hn⟩ := mem_iUnion.1 ht
    have hs : z ∈ ⋃ i, disjointed (B n) i := by
      rw [iUnion_disjointed]
      exact disjointed_subset (fun m => ⋃ r, B m r) n hn
    obtain ⟨i, hi⟩ := mem_iUnion.1 hs
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨i, hn, hi⟩⟩

theorem measure_iUnion_endpointRestartAtom {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (B : ℕ → ℕ → Set α) (hm : ∀ n i, MeasurableSet (B n i)) :
    μ (⋃ n, ⋃ i, B n i) = ∑' q : ℕ × ℕ, μ (endpointRestartAtom B q.1 q.2) := by
  rw [← iUnion_endpointRestartAtom]
  simpa only [iUnion_prod'] using
    (measure_iUnion (μ := μ) (pairwise_disjoint_endpointRestartAtom B)
      (fun q => measurableSet_endpointRestartAtom B hm q.1 q.2))

end
end LeanPractice.PathOverlap.Internal
