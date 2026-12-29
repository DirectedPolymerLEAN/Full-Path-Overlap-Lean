module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.GapBounds
public import LeanPractice.PathOverlap.Internal.ConditionalMean.ProperCumulative
public import LeanPractice.PathOverlap.Internal.ConditionalMean.PatternRecurrence
import Mathlib.Tactic

/-! Actual three-dimensional gap and inclusive renewal mass bounds. The mass
is the existing finite positive-gap mass, not a newly chosen renewal sequence. -/
open scoped BigOperators
open LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal.ConditionalMean
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem actual_renewal_kernel_index :
    (fun (_ : ℕ) (g : ℕ+) => threeDimensionalRenewalGap ((g.val-1)+1)) =
      (fun (_ : ℕ) (g : ℕ+) => threeDimensionalRenewalGap g.val) := by
  funext _i g
  congr 1
  have := g.pos
  omega

theorem actual_renewal_mass_zero :
    DirectedPolymer.renewalMassFunction
      (fun _ g => threeDimensionalRenewalGap g.val) 0 0 (Nat.zero_le _) = 1 := by
  have h := homogeneous_mass_zero (fun n => threeDimensionalRenewalGap (n+1))
  change DirectedPolymer.renewalMassFunction
    (fun _ g => threeDimensionalRenewalGap ((g.val-1)+1)) 0 0 (Nat.zero_le _) = 1 at h
  simpa only [actual_renewal_kernel_index] using h

theorem actual_renewal_mass_recurrence (n : ℕ) :
    DirectedPolymer.renewalMassFunction
      (fun _ g => threeDimensionalRenewalGap g.val) 0 (n+1) (Nat.zero_le _) =
    ∑j∈Finset.range (n+1),threeDimensionalRenewalGap (j+1)*
      DirectedPolymer.renewalMassFunction
        (fun _ g => threeDimensionalRenewalGap g.val) 0 (n-j) (Nat.zero_le _) := by
  have h := homogeneous_mass_recurrence (fun j => threeDimensionalRenewalGap (j+1)) n
  change DirectedPolymer.renewalMassFunction
    (fun _ g => threeDimensionalRenewalGap ((g.val-1)+1)) 0 (n+1) (Nat.zero_le _) =
      ∑j∈Finset.range (n+1),threeDimensionalRenewalGap (j+1)*
        DirectedPolymer.renewalMassFunction
          (fun _ g => threeDimensionalRenewalGap ((g.val-1)+1)) 0 (n-j) (Nat.zero_le _) at h
  simpa only [actual_renewal_kernel_index] using h

theorem actual_renewal_mass_nonneg (n : ℕ) :
    0 ≤ DirectedPolymer.renewalMassFunction
      (fun _ g => threeDimensionalRenewalGap g.val) 0 n (Nat.zero_le _) :=
  renewal_masses_nonneg (fun j => threeDimensionalRenewalGap (j+1))
    (fun t => DirectedPolymer.renewalMassFunction
      (fun _ g => threeDimensionalRenewalGap g.val) 0 t (Nat.zero_le _))
    (fun j => (threeDimensionalRenewalGap_pos _ (Nat.succ_pos j)).le)
    actual_renewal_mass_zero actual_renewal_mass_recurrence n

/-- Exact conversion to the collision/G form used in the original conditional law. -/
theorem actual_renewal_mass_eq_collision_form (n : ℕ) :
    DirectedPolymer.renewalMassFunction
      (fun _ g => threeDimensionalRenewalGap g.val) 0 n (Nat.zero_le _) =
    DirectedPolymer.renewalMassFunction
      (fun _ g => walkCollisionProbability (by decide : 0<3) ((g.val-1)+1) /
        (walkCollisionGreenFunction (by decide : 0<3)).toReal) 0 n (Nat.zero_le _) := by
  have he : (fun (_ : ℕ) (g : ℕ+) => threeDimensionalRenewalGap g.val) =
      (fun (_ : ℕ) (g : ℕ+) => walkCollisionProbability (by decide : 0<3)
        ((g.val-1)+1)/(walkCollisionGreenFunction (by decide : 0<3)).toReal) := by
    funext _i g
    have hg : (g.val-1)+1=g.val := by have := g.pos; omega
    rw [hg]
    rfl
  rw [he]

theorem actual_gap_shifted_power_bounds (n : ℕ) (_hn : 0<n) :
    (1/(64*(walkCollisionGreenFunction (by decide : 0<3)).toReal)) /
        ((n:ℝ)+1)^(3/2:ℝ) ≤ threeDimensionalRenewalGap n ∧
    threeDimensionalRenewalGap n ≤
      (1458/(walkCollisionGreenFunction (by decide : 0<3)).toReal) /
        ((n:ℝ)+1)^(3/2:ℝ) := by
  have hG := walkCollisionGreenFunction_toReal_pos (by decide : 0<3) (by decide : 3≤3)
  have hx : 0<(n:ℝ)+1 := by positivity
  have hp : ((n:ℝ)+1)^(3/2:ℝ) = ((n:ℝ)+1)*Real.sqrt ((n:ℝ)+1) := by
    apply inv_injective
    calc
      _ = Real.rpow ((n:ℝ)+1) (-(3/2:ℝ)) := (Real.rpow_neg hx.le _).symm
      _ = _ := rpow_neg_three_halves_eq _ hx
  rw [hp]
  constructor
  · apply (div_le_iff₀ (mul_pos hx (Real.sqrt_pos.mpr hx))).mpr
    apply (div_le_iff₀ (by positivity : 0<64*(walkCollisionGreenFunction (by decide : 0<3)).toReal)).mpr
    convert three_dimensional_gap_lower_weighted n using 1
    ring
  · apply (le_div_iff₀ (mul_pos hx (Real.sqrt_pos.mpr hx))).mpr
    exact three_dimensional_gap_upper_weighted n

/-- All four constants precede every physical time, block and exterior endpoint. -/
theorem actual_renewal_gap_and_cumulative_bounds :
    ∃ cK CK cU CU : ℝ,0<cK ∧ 0<CK ∧ 0<cU ∧ 0<CU ∧ ∀ n : ℕ,
      (0<n → cK/((n:ℝ)+1)^(3/2:ℝ)≤threeDimensionalRenewalGap n ∧
        threeDimensionalRenewalGap n≤CK/((n:ℝ)+1)^(3/2:ℝ)) ∧
      0≤DirectedPolymer.renewalMassFunction
        (fun _ g => threeDimensionalRenewalGap g.val) 0 n (Nat.zero_le _) ∧
      cU*Real.sqrt ((n:ℝ)+1)≤∑t∈Finset.range (n+1),
        DirectedPolymer.renewalMassFunction
          (fun _ g => threeDimensionalRenewalGap g.val) 0 t (Nat.zero_le _) ∧
      (∑t∈Finset.range (n+1),DirectedPolymer.renewalMassFunction
        (fun _ g => threeDimensionalRenewalGap g.val) 0 t (Nat.zero_le _))≤CU*Real.sqrt ((n:ℝ)+1) := by
  obtain ⟨cU,CU,hcU,hCU,hcum⟩ := proper_renewal_cumulative_bounds
    (fun t => DirectedPolymer.renewalMassFunction
      (fun _ g => threeDimensionalRenewalGap g.val) 0 t (Nat.zero_le _))
    actual_renewal_mass_zero actual_renewal_mass_recurrence
  have hG := walkCollisionGreenFunction_toReal_pos (by decide : 0<3) (by decide : 3≤3)
  refine ⟨1/(64*(walkCollisionGreenFunction (by decide : 0<3)).toReal),
    1458/(walkCollisionGreenFunction (by decide : 0<3)).toReal,
    cU,CU,by positivity,by positivity,hcU,hCU,?_⟩
  intro n
  exact ⟨actual_gap_shifted_power_bounds n,actual_renewal_mass_nonneg n,(hcum n).1,(hcum n).2⟩

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
