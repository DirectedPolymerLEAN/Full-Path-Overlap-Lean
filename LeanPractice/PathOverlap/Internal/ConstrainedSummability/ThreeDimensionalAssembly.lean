module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.EndpointBounds
public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.EndpointCriterion
import Drafts.PathOverlap.Frozen.WalkPinningThreeDimensionalRenewalBlockSpacingBound
import Mathlib.Tactic

/-! Conditional dimension-three assembly at gamma=6/7. The sole mathematical
premise is the approved change-of-measure proposition at that exponent. This
helper does not prove that premise and does not certify any frozen root. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem three_dimensional_constrained_moments_summable_of_change_measure
    (hD3 : ∀η:ℝ,0<η→∃L0:ℕ+,∀L:ℕ+,L0≤L→∃K:ℝ,0<K ∧
      ∀(m:ℕ+) (I:Finset ℕ+) (hI:I⊆Finset.Icc (1:ℕ+) m),m∈I→
        (∑s:WalkSteps 3 (m.val*L.val),
          walkPinningChangeWeight (d:=3) (by decide) L K (6/7:ℝ) (by norm_num) (by norm_num) s I
            (fun k hk=>Nat.mul_le_mul_right L.val
              (show k.val≤m.val from (Finset.mem_Icc.mp (hI hk)).2))*
          walkPinningCoarsePartitionFunction (d:=3) (by decide) (by decide)
            (1+(L.val:ℝ)⁻¹) L s I)/(2*(3:ℝ))^(m.val*L.val)≤
          η^I.card*walkPinningRenewalBlockProbability (d:=3) (by decide) (by decide)
            (m.val*L.val) L I) :
    Summable (fun n:ℕ+=>
      (∑s:WalkSteps 3 n.val,
        Real.rpow (walkPinningConstrainedPartitionFunction (by decide : 0<3)
          (Real.log (1+(walkCollisionGreenFunction (by decide : 0<3)).toReal⁻¹)) s) (6/7:ℝ))/
        (6:ℝ)^n.val) := by
  have hγ : 0<(6/7:ℝ) := by norm_num
  have hγ1 : (6/7:ℝ)<1 := by norm_num
  obtain ⟨C2,hC2,Lsp,hsp⟩:=walk_pinning_three_dimensional_renewal_block_spacing_bound
  obtain ⟨η,hη,hqs,hqm⟩:=exists_suppression_parameter C2 (6/7:ℝ) (6/5:ℝ) hC2 hγ (by norm_num)
  obtain ⟨Lcm,hcm⟩:=hD3 η hη
  let L : ℕ+ := max Lsp Lcm
  obtain ⟨C1,hC1,hspacing⟩:=hsp L (le_max_left _ _)
  obtain ⟨K,_hK,hchanged⟩:=hcm L (le_max_right _ _)
  let z : ℝ := 1+1/(L.val:ℝ)
  let q : ℕ→ℝ := fun n=>(2*(η*C2)^(6/7:ℝ))*(n:ℝ)^(-(6/5:ℝ))
  have hq : ∀n,0≤q n := by
    intro n
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg hη.le hC2.le) _))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hq0 : q 0=0 := by
    norm_num [q]
  have hz1 : 1<z := by
    dsimp only [z]
    exact lt_add_of_pos_right _ (one_div_pos.mpr (Nat.cast_pos.mpr L.pos))
  have hbound (m:ℕ+) :
      (∑s:WalkSteps 3 (m.val*L.val),
        (walkPinningRenewalConstrainedPartitionFunction (by decide : 0<3) (by decide : 3≤3) z s)^(6/7:ℝ))/
          (6:ℝ)^(m.val*L.val)≤
      C1^(6/7:ℝ)*finiteConstrainedChainSum (fun i j=>q (j-i)) m.val := by
    have hm:=endpoint_bound_of_changed_averages (6/7:ℝ) η C1 C2 hγ hγ1 hη.le hC1.le hC2.le m L K
      (fun I hI hm=>by
        simpa only [one_div,show 2*(3:ℝ)=6 by norm_num] using hchanged m I hI hm)
      (hspacing m)
    simpa only [z,q,show (-(7/5:ℝ))*(6/7:ℝ)=-(6/5:ℝ) by norm_num] using hm
  have hs:=block_renewal_moments_summable_of_chain_bound L z (6/7:ℝ) (C1^(6/7:ℝ))
    (zero_lt_one.trans hz1).le q hq hq0 hqs hqm hbound
  have hs' : Summable (fun m:ℕ=>
      (∑s:WalkSteps 3 ((m+1)*L.val),
        Real.rpow (walkPinningRenewalConstrainedPartitionFunction (by decide : 0<3)
          (by decide : 3≤3) z s) (6/7:ℝ))/(2*(3:ℝ))^((m+1)*L.val)) := by
    simpa only [Real.rpow_eq_pow, Nat.cast_ofNat, show 2*(3:ℝ)=6 by norm_num] using hs
  have hout:=constrained_moments_summable_at_threshold_of_block_renewal
    (by decide : 0<3) (by decide : 3≤3) hz1 hγ L hs'
  simpa only [Real.rpow_eq_pow, Nat.cast_ofNat, show 2*(3:ℝ)=6 by norm_num] using hout

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
