module

public import LeanPractice.PathOverlap.RevisedDefinitions
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.PointToPointPartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPointToPointPartitionFunction
import LeanPractice.PathOverlap.Internal.EndpointPartitionMaxima
import Mathlib.Data.Finset.Max

/-! The two maximum values exist and are unique for every finite horizon.
The finite path set supplies candidates; the upper bound covers all sites. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem exists_unique_normalized_partition_function_maxima : (
∀ (d : ℕ) (hd : 0 < d)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
  (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ),
  ∃! m : ℝ × ℝ,
    (∀ n : ℕ, n ≤ N → normalizedPartitionFunction hd ν β hExp ω n ≤ m.1) ∧
    (∃ n : ℕ, n ≤ N ∧ normalizedPartitionFunction hd ν β hExp ω n = m.1) ∧
    (∀ n : ℕ, n ≤ N → ∀ x : LatticeSite d,
      normalizedPointToPointPartitionFunction hd ν β hExp ω n x ≤ m.2) ∧
    (∃ n : ℕ, n ≤ N ∧ ∃ x : LatticeSite d,
      normalizedPointToPointPartitionFunction hd ν β hExp ω n x = m.2)
) := by
  intro d hd ν _ β hExp ω N
  classical
  let plane (n : Fin (N + 1)) := normalizedPartitionFunction hd ν β hExp ω n.val
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ plane Finset.univ_nonempty
  let I := Σ n : Fin (N + 1), WalkSteps d n.val
  let endpoint (q : I) := walkPositionAt hd q.2 q.1.val (le_refl q.1.val)
  let point (q : I) := normalizedPointToPointPartitionFunction hd ν β hExp ω q.1.val
    (endpoint q)
  have hI : (Finset.univ : Finset I).Nonempty := by
    exact ⟨⟨⟨0, Nat.zero_lt_succ N⟩, fun k => Fin.elim0 k⟩, Finset.mem_univ _⟩
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ point hI
  have hplane (n : ℕ) (hn : n ≤ N) :
      normalizedPartitionFunction hd ν β hExp ω n ≤ plane a :=
    ha ⟨n, Nat.lt_succ_of_le hn⟩ (Finset.mem_univ _)
  have hpoint (n : ℕ) (hn : n ≤ N) (x : LatticeSite d) :
      normalizedPointToPointPartitionFunction hd ν β hExp ω n x ≤ point b := by
    by_cases hx : ∃ s : WalkSteps d n, walkPositionAt hd s n (le_refl n) = x
    · obtain ⟨s, rfl⟩ := hx
      exact hb ⟨⟨n, Nat.lt_succ_of_le hn⟩, s⟩ (Finset.mem_univ _)
    · have hzero := normalizedPointToPointPartitionFunction_eq_zero_of_unreachable
        hd ν β hExp ω n x (fun s h => hx ⟨s, h⟩)
      rw [hzero]
      exact normalizedPointToPointPartitionFunction_nonneg hd ν β hExp ω b.1.val
        (endpoint b)
  refine ⟨(plane a, point b), ⟨hplane, ?_, hpoint, ?_⟩, ?_⟩
  · exact ⟨a.val, Nat.le_of_lt_succ a.isLt, rfl⟩
  · exact ⟨b.1.val, Nat.le_of_lt_succ b.1.isLt, endpoint b, rfl⟩
  · intro z hz
    apply Prod.ext
    · apply le_antisymm
      · obtain ⟨n, hn, heq⟩ := hz.2.1
        rw [← heq]
        exact hplane n hn
      · exact hz.1 a.val (Nat.le_of_lt_succ a.isLt)
    · apply le_antisymm
      · obtain ⟨n, hn, x, heq⟩ := hz.2.2.2
        rw [← heq]
        exact hpoint n hn x
      · exact hz.2.2.1 b.1.val (Nat.le_of_lt_succ b.1.isLt) (endpoint b)

end
end LeanPractice.PathOverlap.Internal
