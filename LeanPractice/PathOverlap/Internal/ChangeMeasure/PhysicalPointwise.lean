module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.ActualPointwise
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.BlockPatterns
import Mathlib.Tactic

/-! Physical block membership supplies every carrier condition of the
pointwise reduction, uniformly in the chosen nonempty marked subsets. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
open LeanPractice.PathOverlap.Providers
public section

theorem physical_pattern_family_properties (m : ℕ) (L : ℕ+) (I : Finset ℕ)
    (hI : I ⊆ Finset.Icc 1 m) :
    let B := fun j : I => Finset.Icc ((j.val - 1) * L.val + 1) (j.val * L.val)
    ∀ v : (j : I) → ↥((B j).powerset.filter Finset.Nonempty),
      (∀ j : I, (v j).val.card ≤ L.val) ∧
      (∀ j : I, ∀ x ∈ (v j).val, 0 < x) ∧
      (∀ i j : I, i < j → ∀ x ∈ (v i).val, ∀ y ∈ (v j).val, x < y) := by
  dsimp only
  intro v
  have hsub (j : I) : (v j).val ⊆ Finset.Icc ((j.val - 1) * L.val + 1) (j.val * L.val) :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp (v j).property).1
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have hj1 : 1 ≤ j.val := (Finset.mem_Icc.mp (hI j.property)).1
    have hprod : j.val * L.val = (j.val - 1) * L.val + L.val := by
      calc
        _ = ((j.val - 1) + 1) * L.val :=
          congrArg (fun n : ℕ => n * L.val) (Nat.sub_add_cancel hj1).symm
        _ = _ := by rw [Nat.add_mul, one_mul]
    have hcard : (Finset.Icc ((j.val - 1) * L.val + 1) (j.val * L.val)).card = L.val := by
      rw [Nat.card_Icc, hprod]
      omega
    exact (Finset.card_le_card (hsub j)).trans_eq hcard
  · intro j x hx
    have hlo := (Finset.mem_Icc.mp (hsub j hx)).1
    omega
  · intro i j hij x hx y hy
    have hxi := (Finset.mem_Icc.mp (hsub i hx)).2
    have hyj := (Finset.mem_Icc.mp (hsub j hy)).1
    have hij' : i.val ≤ j.val - 1 := by have h : i.val < j.val := hij; omega
    have hmul := Nat.mul_le_mul_right L.val hij'
    omega

/-- One fixed constant works for every physical family and all spatial
configurations. No full-path average or crossing density is factored here. -/
theorem exists_actual_physical_block_reduction :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (m : ℕ) (L : ℕ+) (I : Finset ℕ),
      I ⊆ Finset.Icc 1 m →
      let B := fun j : I => Finset.Icc ((j.val - 1) * L.val + 1) (j.val * L.val)
      ∀ v : (j : I) → ↥((B j).powerset.filter Finset.Nonempty),
      ∀ y : ℕ → LatticeSite 3,
      let w : ℕ → ℕ → ℝ := fun i j =>
        simpleWalkTransitionProbability (by decide : 0 < 3) (j - i) (y j - y i) /
          (walkCollisionGreenFunction (by decide : 0 < 3)).toReal
      finiteChainWeight (fun i j => (1 + 1 / (L : ℝ)) * w i j) 0
          (Finset.univ.biUnion (fun j : I => (v j).val)) ≤
        C0 ^ I.card * ∏ j : I,
          threeDimensionalRenewalGap ((v j).val.min' (Finset.mem_filter.mp (v j).property).2 -
            (((Finset.univ.filter (fun i : I => i < j)).biUnion (fun i : I => (v i).val)).sup id)) *
          finiteChainWeight w ((v j).val.min' (Finset.mem_filter.mp (v j).property).2)
            ((v j).val.erase ((v j).val.min' (Finset.mem_filter.mp (v j).property).2)) := by
  obtain ⟨C0, hC0, hbound⟩ := exists_actual_ordered_blocks_reduction
  refine ⟨C0, hC0, ?_⟩
  intro m L I hI
  dsimp only
  intro v y
  obtain ⟨hcard, hpos, horder⟩ := physical_pattern_family_properties m L I hI v
  have h := hbound I L Finset.univ (fun j : I => (v j).val)
    (fun j => (Finset.mem_filter.mp (v j).property).2)
    (fun j _ => hcard j) (fun j _ => hpos j)
    (fun i _ j _ => horder i j) y
  simpa only [Finset.card_univ, Fintype.card_coe] using h

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
