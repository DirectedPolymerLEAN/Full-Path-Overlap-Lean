module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointCoordinates
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointAverageReindexing
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.PhysicalLocalAverageBound
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.ActualEndpointSlices
import Mathlib.Tactic

/-!
# Uniform local averages in the physical endpoint coordinates

The cutoff is chosen before every physical block family and endpoint tuple.
Canonical subtraction coordinates and finite family reindexing transport the
closed physical local estimate, keeping each incoming gap fixed and the full
original path average. No local estimate is assumed by the caller.
-/

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

open LeanPractice.PathOverlap.Internal.RenewalComparison
open LeanPractice.PathOverlap.Providers

public section

/-- The actual full-path weighted internal sum is uniformly small outside the
inclusive short-span range, in precisely the finite endpoint coordinates. -/
theorem endpoint_internal_averages_eventually_small
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ L0 : ℕ+, ∀ L : ℕ+, L0 ≤ L → ∃ K : ℝ, 0 < K ∧
      ∀ (m : ℕ+) (I : Finset ℕ+) (hI : I ⊆ Finset.Icc 1 m)
        (n : ℕ) (e : Fin (n + 1) ≃o ↥I),
      let ν := fun j => (e j).val
      let offset := fun j => ((ν j).val - 1) * L.val
      let R := fun j => (ν j).val * L.val
      let P := fun j => if j = Fin.last n then
        (Finset.Icc (offset j + 1) (R j)).image (fun a => (a, R j)) else
        ((Finset.Icc (offset j + 1) (R j)) ×ˢ (Finset.Icc (offset j + 1) (R j))).filter
          (fun v : ℕ × ℕ => v.1 ≤ v.2)
      ∀ (x : (j : Fin (n + 1)) → ↥(P j))
        (w : WalkSteps 3 (m.val * L.val) → ℕ → ℕ → ℝ),
      (∀ (s : WalkSteps 3 (m.val * L.val)) (i j : ℕ) (hij : i < j)
          (hjN : j ≤ m.val * L.val),
        w s i j = simpleWalkTransitionProbability (by decide : 0 < 3) (j - i)
          (walkPositionAt (by decide : 0 < 3) s j hjN -
            walkPositionAt (by decide : 0 < 3) s i (hij.le.trans hjN)) /
              (walkCollisionGreenFunction (by decide : 0 < 3)).toReal) →
      let c := fun j : Fin (n + 1) => threeDimensionalRenewalGap
        ((x j).val.1 - (if j.val = 0 then 0 else (x ⟨j.val - 1, by omega⟩).val.2))
      (∑ s : WalkSteps 3 (m.val * L.val),
        walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s I
          (fun j hj => Nat.mul_le_mul_right L.val (Finset.mem_Icc.mp (hI hj)).2) *
        ∑ B : (j : Fin (n + 1)) → ↥((Finset.Ioo (x j).val.1 (x j).val.2).powerset),
          ∏ j, c j * (if (x j).val.1 = (x j).val.2 then 1 else
            finiteChainWeight (w s) (x j).val.1 (insert (x j).val.2 (B j).val))) /
              (6 : ℝ) ^ (m.val * L.val) ≤
        ∏ j, c j * DirectedPolymer.renewalMassFunction
          (fun _ g => threeDimensionalRenewalGap g.val)
          0 ((x j).val.2 - (x j).val.1) (Nat.zero_le _) *
            (δ + if (((x j).val.2 - (x j).val.1 : ℕ) : ℝ) ≤ ε * (L.val : ℝ)
              then 1 else 0) := by
  obtain ⟨L0, hlocal⟩ := physical_local_averages_eventually_small γ hγ hγ1 ε δ hε hδ
  refine ⟨L0, ?_⟩
  intro L hL
  obtain ⟨K, hK, hbound⟩ := hlocal L hL
  refine ⟨K, hK, ?_⟩
  intro m I hI n e ν offset R P x w hW c
  obtain ⟨a, b, _hcanonical, hcoord, _hlast⟩ := exists_endpoint_relative_coordinates n L ν x
  let f : Fin (n + 1) ≃ ↥I := e.toEquiv
  let aI := fun i : I => a (f.symm i)
  let bI := fun i : I => b (f.symm i)
  let cI := fun i : I => c (f.symm i)
  let oI := fun i : I => (i.val.val - 1) * L.val
  have hlabel (i : I) : ν (f.symm i) = i.val :=
    congrArg Subtype.val (f.apply_symm_apply i)
  have ho (i : I) : oI i = offset (f.symm i) := by
    dsimp only [oI, offset]
    rw [hlabel]
  have hI' : ∀ j ∈ I, j.val ≤ m.val := by
    intro j hj
    exact (Finset.mem_Icc.mp (hI hj)).2
  have hab (i : I) : aI i ≤ bI i := (hcoord (f.symm i)).2.1
  have ha (i : I) : 1 ≤ (aI i).val := (hcoord (f.symm i)).1
  have hc (i : I) : 0 ≤ cI i := actual_renewal_gap_nonneg_all _
  let aa := fun i : I => oI i + (aI i).val
  let bb := fun i : I => oI i + (bI i).val
  let aa0 := fun i : I => (x (f.symm i)).val.1
  let bb0 := fun i : I => (x (f.symm i)).val.2
  have haa : aa = aa0 := by
    funext i
    change oI i + (a (f.symm i)).val = (x (f.symm i)).val.1
    rw [ho]
    exact (hcoord (f.symm i)).2.2.1
  have hbb : bb = bb0 := by
    funext i
    change oI i + (b (f.symm i)).val = (x (f.symm i)).val.2
    rw [ho]
    exact (hcoord (f.symm i)).2.2.2.1
  let G := fun s : WalkSteps 3 (m.val * L.val) =>
    walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s I
      (fun j hj => Nat.mul_le_mul_right L.val (hI' j hj))
  let F (u v : I → ℕ) : ℝ :=
    (∑ s : WalkSteps 3 (m.val * L.val), G s *
      ∑ B : (i : I) → ↥((Finset.Ioo (u i) (v i)).powerset),
        ∏ i, cI i * (if u i = v i then 1 else
          finiteChainWeight (w s) (u i) (insert (v i) (B i).val))) /
            (6 : ℝ) ^ (m.val * L.val)
  have htransport : F aa bb = F aa0 bb0 := congrArg₂ F haa hbb
  have hsource := hbound m.val I hI' aI bI hab ha cI hc w hW
  dsimp only at hsource
  change F aa bb ≤ _ at hsource
  have hleft := weighted_average_sum_products_equiv_reindex f.symm
    (fun j => (Finset.Ioo (x j).val.1 (x j).val.2).powerset) G
    (fun s j B => c j * (if (x j).val.1 = (x j).val.2 then 1 else
      finiteChainWeight (w s) (x j).val.1 (insert (x j).val.2 B)))
    ((6 : ℝ) ^ (m.val * L.val))
  change _ = F aa0 bb0 at hleft
  let Q := fun j : Fin (n + 1) => c j * DirectedPolymer.renewalMassFunction
    (fun _ g => threeDimensionalRenewalGap g.val)
    0 ((x j).val.2 - (x j).val.1) (Nat.zero_le _) *
      (δ + if (((x j).val.2 - (x j).val.1 : ℕ) : ℝ) ≤ ε * (L.val : ℝ) then 1 else 0)
  have hright : (∏ i : I, cI i * DirectedPolymer.renewalMassFunction
      (fun _ g => threeDimensionalRenewalGap g.val)
      0 ((bI i).val - (aI i).val) (Nat.zero_le _) *
      (δ + if (((bI i).val - (aI i).val : ℕ) : ℝ) ≤ ε * (L.val : ℝ) then 1 else 0)) =
      ∏ j, Q j := by
    calc
      _ = ∏ i : I, Q (f.symm i) := by
        apply Finset.prod_congr rfl
        intro i _
        dsimp only [Q, aI, bI, cI]
        rw [(hcoord (f.symm i)).2.2.2.2]
      _ = _ := f.symm.prod_comp Q
  exact hleft.trans_le (htransport.symm ▸ hsource) |>.trans_eq hright

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
