module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.Coefficient
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! One epsilon and eventual integer scale for the same finite coefficient. -/
open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
public section

theorem exists_uniform_coefficient_cutoff (u : ℕ → ℝ) (c C cU CU : ℝ)
    (hc : 0<c) (hC : 0<C) (hcU : 0<cU) (hCU : 0<CU) (hu : ∀n,0≤u n)
    (hlo : ∀n:ℕ,cU*Real.sqrt ((n:ℝ)+1)≤∑t∈Finset.range (n+1),u t)
    (hhi : ∀n:ℕ,(∑t∈Finset.range (n+1),u t)≤CU*Real.sqrt ((n:ℝ)+1))
    (rho : ℝ) (hrho : 0<rho) :
    ∃ epsilon : ℝ, 0<epsilon ∧ epsilon≤1/4 ∧ ∃ L0 : ℕ+, 4≤L0.val ∧
      ∀ L : ℕ+, L0≤L →
        let r := ⌊epsilon*(L.val:ℝ)⌋₊
        r≤L.val/4 ∧
        2*((3*C/c)*((∑t∈Finset.range (r+1),u t)/
          (∑t∈Finset.range (L.val/4+1),u t)))≤rho := by
  let B := 6*C*CU/(c*cU)
  have hB : 0<B := by dsimp only [B]; positivity
  let epsilon := min (1/8:ℝ) ((rho/(4*B))^2)
  have heps : 0<epsilon := lt_min (by norm_num : (0:ℝ)<1/8) (sq_pos_of_pos (show 0<rho/(4*B) by positivity))
  have hepsquarter : epsilon≤1/4 := (min_le_left _ _).trans (by norm_num)
  have hs : Real.sqrt epsilon≤rho/(4*B) :=
    (Real.sqrt_le_left (by positivity)).mpr (min_le_right _ _)
  have hsmall : 4*B*Real.sqrt epsilon≤rho := by
    calc
      _ ≤ 4*B*(rho/(4*B)) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = rho := by field_simp [hB.ne']
  obtain ⟨M,hM⟩ := exists_nat_ge (max (4:ℝ) (1/epsilon))
  have hM4 : 4≤M := by exact_mod_cast (le_trans (le_max_left (4:ℝ) (1/epsilon)) hM)
  let L0 : ℕ+ := ⟨M,by omega⟩
  refine ⟨epsilon,heps,hepsquarter,L0,hM4,?_⟩
  intro L hL
  have hML : M≤L.val := hL
  have hL4 : 4≤L.val := hM4.trans hML
  have hLpos : 0<(L.val:ℝ) := by exact_mod_cast L.pos
  have hInv : 1/epsilon≤(L.val:ℝ) :=
    (le_trans (le_max_right (4:ℝ) (1/epsilon)) hM).trans (by exact_mod_cast hML)
  have hone : 1≤epsilon*(L.val:ℝ) := by
    have h := (div_le_iff₀ heps).mp hInv
    simpa only [mul_comm] using h
  let r := ⌊epsilon*(L.val:ℝ)⌋₊
  have hrf : (r:ℝ)≤epsilon*(L.val:ℝ) := Nat.floor_le (by positivity)
  have h4r : 4*r≤L.val := by
    have h := mul_le_mul_of_nonneg_right hepsquarter hLpos.le
    have hreal : (4:ℝ)*(r:ℝ)≤(L.val:ℝ) := by nlinarith only [hrf,h]
    exact_mod_cast hreal
  have hr : r≤L.val/4 := by omega
  refine ⟨hr,?_⟩
  have hratio : ((r:ℝ)+1)/(L.val:ℝ)≤2*epsilon := by
    apply (div_le_iff₀ hLpos).mpr
    nlinarith only [hrf,hone]
  have hsqrt : Real.sqrt (((r:ℝ)+1)/(L.val:ℝ))≤2*Real.sqrt epsilon := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [hratio,Real.sq_sqrt heps.le,heps.le]
  have hcoef := coefficient_le u c C cU CU hc hC hcU hCU hu hlo hhi L.val r hL4
  calc
    _ ≤ 2*(B*Real.sqrt (((r:ℝ)+1)/(L.val:ℝ))) :=
      mul_le_mul_of_nonneg_left hcoef (by norm_num)
    _ ≤ 2*(B*(2*Real.sqrt epsilon)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt hB.le) (by norm_num)
    _ = 4*B*Real.sqrt epsilon := by ring
    _ ≤ rho := hsmall

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
