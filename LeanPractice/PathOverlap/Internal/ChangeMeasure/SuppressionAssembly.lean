module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.CoarseEndpointReduction
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointAverageBound
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.EndpointPenalties
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.RenewalEndpointIdentity
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteAverageBound
import Mathlib.Tactic

/-! Assembly of the dimension-three change of measure. The deterministic
crossing constant is chosen first. The coupled short-span penalty then chooses
one span scale, and the actual local estimate chooses its cutoff before every
physical block family. The final comparison keeps the original terminal event. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal.RenewalComparison
public section

theorem three_dimensional_change_measure_estimate :
    ∀ (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (η : ℝ), 0 < η →
      ∃ L0 : ℕ+, ∀ L : ℕ+, L0 ≤ L →
        ∃ K : ℝ, 0 < K ∧
          ∀ (m : ℕ+) (I : Finset ℕ+) (hI : I ⊆ Finset.Icc (1 : ℕ+) m), m ∈ I →
            (∑ s : WalkSteps 3 (m.val * L.val),
              walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s I
                (fun k hk => Nat.mul_le_mul_right L.val (Finset.mem_Icc.mp (hI hk)).2) *
              walkPinningCoarsePartitionFunction (by decide : 0 < 3) (by decide : 3 ≤ 3)
                (1 + (L.val : ℝ)⁻¹) L s I) / (2 * (3 : ℝ)) ^ (m.val * L.val) ≤
            η ^ I.card * walkPinningRenewalBlockProbability
              (by decide : 0 < 3) (by decide : 3 ≤ 3) (m.val * L.val) L I := by
  obtain ⟨C0, hC0, hpoint⟩ := exists_coarse_partition_endpoint_reduction
  intro γ hγ hγ1 η hη
  let ρ := η / (2 * C0)
  have hρ : 0 < ρ := div_pos hη (mul_pos (by norm_num) hC0)
  have hchoice : C0 * (ρ + ρ) = η := by
    dsimp only [ρ]
    field_simp
    ring
  obtain ⟨ε, hε, _hεsmall, Lpen, _hLpen4, hpen⟩ := actual_endpoint_penalty_bound ρ hρ
  obtain ⟨Lloc, hlocal⟩ := endpoint_internal_averages_eventually_small γ hγ hγ1 ε ρ hε hρ
  refine ⟨max Lpen Lloc, ?_⟩
  intro L hL
  have hLp : Lpen ≤ L := le_trans (le_max_left _ _) hL
  have hLl : Lloc ≤ L := le_trans (le_max_right _ _) hL
  obtain ⟨K, hK, havg⟩ := hlocal L hLl
  refine ⟨K, hK, ?_⟩
  intro m I hI hm
  obtain ⟨n, e, hc, _hn, _he, _hmono, _hlabels, _hlast⟩ :=
    exists_physical_block_enumeration I m hI hm
  let ν := fun j : Fin (n + 1) => (e j).val
  let o := fun j => ((ν j).val - 1) * L.val
  let R := fun j => (ν j).val * L.val
  let P := fun j => if j = Fin.last n then
    (Finset.Icc (o j + 1) (R j)).image (fun a => (a, R j)) else
    ((Finset.Icc (o j + 1) (R j)) ×ˢ (Finset.Icc (o j + 1) (R j))).filter
      (fun v : ℕ × ℕ => v.1 ≤ v.2)
  let y (s : WalkSteps 3 (m.val * L.val)) (k : ℕ) : LatticeSite 3 := fun r =>
    ∑ j : Fin (m.val * L.val),
      if j.val < k ∧ (s j).1 = r then (if (s j).2 then (1 : ℤ) else -1) else 0
  let w := fun s i j => simpleWalkTransitionProbability (by decide : 0 < 3)
    (j - i) (y s j - y s i) / (walkCollisionGreenFunction (by decide : 0 < 3)).toReal
  have hW (s : WalkSteps 3 (m.val * L.val)) (i j : ℕ) (hij : i < j)
      (hjN : j ≤ m.val * L.val) :
      w s i j = simpleWalkTransitionProbability (by decide : 0 < 3) (j - i)
        (walkPositionAt (by decide : 0 < 3) s j hjN -
          walkPositionAt (by decide : 0 < 3) s i (hij.le.trans hjN)) /
            (walkCollisionGreenFunction (by decide : 0 < 3)).toReal := rfl
  let c := fun (x : (j : Fin (n + 1)) → ↥(P j)) j => threeDimensionalRenewalGap
    ((x j).val.1 - (if j.val = 0 then 0 else (x ⟨j.val - 1, by omega⟩).val.2))
  let u := fun t => DirectedPolymer.renewalMassFunction
    (fun _ g => threeDimensionalRenewalGap g.val) 0 t (Nat.zero_le _)
  let W := fun x : (j : Fin (n + 1)) → ↥(P j) =>
    ∏ j, c x j * u ((x j).val.2 - (x j).val.1)
  let χ := fun (x : (j : Fin (n + 1)) → ↥(P j)) j =>
    if (((x j).val.2 - (x j).val.1 : ℕ) : ℝ) ≤ ε * (L.val : ℝ) then (1 : ℝ) else 0
  let H := fun (s : WalkSteps 3 (m.val * L.val)) (x : (j : Fin (n + 1)) → ↥(P j)) =>
    ∑ B : (j : Fin (n + 1)) → ↥((Finset.Ioo (x j).val.1 (x j).val.2).powerset),
      ∏ j, c x j * (if (x j).val.1 = (x j).val.2 then 1 else
        finiteChainWeight (w s) (x j).val.1 (insert (x j).val.2 (B j).val))
  let g := fun s : WalkSteps 3 (m.val * L.val) =>
    walkPinningChangeWeight (by decide : 0 < 3) L K γ hγ hγ1 s I
      (fun k hk => Nat.mul_le_mul_right L.val (Finset.mem_Icc.mp (hI hk)).2)
  let F := fun s : WalkSteps 3 (m.val * L.val) =>
    walkPinningCoarsePartitionFunction (by decide : 0 < 3) (by decide : 3 ≤ 3)
      (1 + 1 / (L : ℝ)) L s I
  have hpt (s : WalkSteps 3 (m.val * L.val)) : F s ≤ C0 ^ I.card * ∑ x, H s x :=
    hpoint m L I hI hm n e s
  have ha (x : (j : Fin (n + 1)) → ↥(P j)) :
      (∑ s, g s * H s x) / (6 : ℝ) ^ (m.val * L.val) ≤ W x * ∏ j, (ρ + χ x j) := by
    have hh := havg m I hI n e x w hW
    dsimp only at hh
    change (∑ s, g s * H s x) / (6 : ℝ) ^ (m.val * L.val) ≤
      ∏ j, (c x j * u ((x j).val.2 - (x j).val.1)) * (ρ + χ x j) at hh
    exact hh.trans_eq (Finset.prod_mul_distrib)
  have hsum := finite_average_le_sum_of_bounds g F H
    (fun x => W x * ∏ j, (ρ + χ x j)) ((6 : ℝ) ^ (m.val * L.val))
    (C0 ^ I.card) (pow_nonneg (by norm_num) _) (pow_nonneg hC0.le _)
    (fun s => walkPinningChangeWeight_nonneg (by decide : 0 < 3) L K γ hγ hγ1 s I _) hpt ha
  have hp := hpen L hLp n ν e.strictMono ρ hρ.le
  dsimp only at hp
  change (∑ x, W x * ∏ j, (ρ + χ x j)) ≤ (ρ + ρ) ^ (n + 1) * ∑ x, W x at hp
  have hmass := renewal_block_probability_eq_endpoint_mass m L I hI hm n e
  dsimp only at hmass
  change _ = ∑ x, W x at hmass
  have hpow : (ρ + ρ) ^ (n + 1) = (ρ + ρ) ^ I.card := congrArg (fun k => (ρ + ρ) ^ k) hc
  have hfinal : (∑ s, g s * F s) / (6 : ℝ) ^ (m.val * L.val) ≤
      η ^ I.card * walkPinningRenewalBlockProbability
        (by decide : 0 < 3) (by decide : 3 ≤ 3) (m.val * L.val) L I := by
    calc
      _ ≤ C0 ^ I.card * ((ρ + ρ) ^ (n + 1) * ∑ x, W x) :=
        hsum.trans (mul_le_mul_of_nonneg_left hp (pow_nonneg hC0.le _))
      _ = _ := by rw [hpow, ← mul_assoc, ← mul_pow, hchoice, ← hmass]
  simpa only [g, F, one_div, show 2 * (3 : ℝ) = 6 by norm_num] using hfinal

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
