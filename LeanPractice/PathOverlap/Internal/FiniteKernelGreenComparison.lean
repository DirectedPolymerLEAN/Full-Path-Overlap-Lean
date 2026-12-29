module

public import LeanPractice.PathOverlap.Internal.FiniteKernelQuadraticForms
import Mathlib.Tactic

/-! Finite quadratic lower bounds extending `FiniteKernelQuadraticForms`. -/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

variable {G : Type*} [AddCommGroup G]

theorem kernel_square_coeff_zero (f : FiniteKernel G) :
    (f * kernelReflect f).coeff 0 = ∑ x ∈ f.coeff.support, f.coeff x ^ 2 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  simp only [Finsupp.sum, add_zero, kernelReflect_coeff, neg_neg, pow_two]

theorem kernel_square_coeff_zero_nonneg (f : FiniteKernel G) :
    0 ≤ (f * kernelReflect f).coeff 0 := by
  rw [kernel_square_coeff_zero]
  exact Finset.sum_nonneg fun x _ => sq_nonneg _

theorem kernelReflect_square (f : FiniteKernel G) :
    kernelReflect (f * kernelReflect f) = f * kernelReflect f := by
  rw [map_mul, kernelReflect_involutive, mul_comm]

theorem kernel_square_coeff_neg (f : FiniteKernel G) (x : G) :
    (f * kernelReflect f).coeff (-x) = (f * kernelReflect f).coeff x := by
  have h := congrArg (fun k : FiniteKernel G => k.coeff x) (kernelReflect_square f)
  simpa only [kernelReflect_coeff] using h

theorem kernel_square_coeff_lower (f : FiniteKernel G) (x : G) :
    -(f * kernelReflect f).coeff 0 ≤ (f * kernelReflect f).coeff x := by
  classical
  let u : FiniteKernel G := AddMonoidAlgebra.single x 1
  let F := f * kernelReflect f
  have hu : u * kernelReflect u = 1 := by
    simp only [u, kernelReflect_single, AddMonoidAlgebra.single_mul_single, add_neg_cancel,
      mul_one, ← AddMonoidAlgebra.one_def]
  have hpoly : (f + u * f) * kernelReflect (f + u * f) =
      F + kernelReflect u * F + u * F + F := by
    rw [map_add, map_mul]
    calc
      _ = F + kernelReflect u * F + u * F + (u * kernelReflect u) * F := by
        dsimp only [F]
        ring
      _ = _ := by rw [hu, one_mul]
  have hpos := kernel_square_coeff_zero_nonneg (f + u * f)
  rw [hpoly] at hpos
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, u, kernelReflect_single,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_neg, add_zero] at hpos
  have hsym := kernel_square_coeff_neg f x
  change -F.coeff 0 ≤ F.coeff x
  change F.coeff (-x) = F.coeff x at hsym
  linarith only [hpos, hsym]

theorem kernel_square_average_lower (f H : FiniteKernel G)
    (hH : ∀ x, 0 ≤ H.coeff x) (hMass : kernelMass H = 1) :
    (2 * H.coeff 0 - 1) * (f * kernelReflect f).coeff 0 ≤
      ((f * kernelReflect f) * H).coeff 0 := by
  classical
  let F := f * kernelReflect f
  let K := H - AddMonoidAlgebra.single (0 : G) (H.coeff 0)
  have hK : ∀ x, 0 ≤ K.coeff x := by
    intro x
    dsimp only [K]
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hx
    · subst x
      exact sub_nonneg.mpr le_rfl
    · simpa only [sub_zero] using hH x
  have hmK : kernelMass K = 1 - H.coeff 0 := by
    dsimp only [K]
    rw [map_sub, hMass, kernelMass_single]
  have hF : ∀ x, (-F).coeff x ≤ F.coeff 0 := by
    intro x
    change -F.coeff x ≤ F.coeff 0
    have hl := kernel_square_coeff_lower f x
    change -F.coeff 0 ≤ F.coeff x at hl
    linarith only [hl]
  have hb := finiteKernel_mul_le_mass (-F) K (F.coeff 0) hF hK 0
  rw [hmK, neg_mul, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at hb
  have hdecomp : F * H = F * K + F * AddMonoidAlgebra.single 0 (H.coeff 0) := by
    dsimp only [K]
    ring
  rw [hdecomp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_mul_single_apply,
    neg_zero, add_zero] 
  change (2 * H.coeff 0 - 1) * F.coeff 0 ≤ (F * K).coeff 0 + F.coeff 0 * H.coeff 0
  nlinarith only [hb]

theorem kernel_square_lazy_lower (f H : FiniteKernel G)
    (hH : ∀ x, 0 ≤ H.coeff x) (hMass : kernelMass H = 1)
    (r : ℝ) (hr : 0 ≤ r) :
    (1 - r + 2 * r * H.coeff 0) * (f * kernelReflect f).coeff 0 ≤
      ((f * kernelReflect f) * (1 + r • H)).coeff 0 := by
  have h := mul_le_mul_of_nonneg_left (kernel_square_average_lower f H hH hMass) hr
  rw [mul_add, mul_one, mul_smul_comm, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_smul]
  change (1 - r + 2 * r * H.coeff 0) * (f * kernelReflect f).coeff 0 ≤
    (f * kernelReflect f).coeff 0 + r * ((f * kernelReflect f) * H).coeff 0
  nlinarith only [h]

theorem kernel_square_mul_even (f P : FiniteKernel G) (hP : kernelReflect P = P) (n : ℕ) :
    (f * kernelReflect f) * P ^ (2 * n) =
      (f * P ^ n) * kernelReflect (f * P ^ n) := by
  rw [map_mul, map_pow, hP]
  rw [show 2 * n = n + n by omega, pow_add]
  ring

theorem kernel_square_lazy_lower_eta (f H : FiniteKernel G)
    (hH : ∀ x, 0 ≤ H.coeff x) (hMass : kernelMass H = 1)
    (r η : ℝ) (hr : 0 ≤ r) (hη : η ≤ H.coeff 0) :
    (1 - r + 2 * r * η) * (f * kernelReflect f).coeff 0 ≤
      ((f * kernelReflect f) * (1 + r • H)).coeff 0 := by
  have hbase := kernel_square_lazy_lower f H hH hMass r hr
  have hE := kernel_square_coeff_zero_nonneg f
  have hm := mul_le_mul_of_nonneg_right hη (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr) hE)
  nlinarith only [hbase, hm]

omit [AddCommGroup G] in
theorem finiteKernel_exists_abs_bound (F : FiniteKernel G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |F.coeff x| ≤ M := by
  classical
  let M : ℝ := ∑ x ∈ F.coeff.support, |F.coeff x|
  have hM : 0 ≤ M := Finset.sum_nonneg fun x _ => abs_nonneg _
  refine ⟨M, hM, fun x => ?_⟩
  by_cases hx : F.coeff x = 0
  · simpa only [hx, abs_zero] using hM
  · exact Finset.single_le_sum (fun y _ => abs_nonneg (F.coeff y))
      (Finsupp.mem_support_iff.mpr hx)

theorem finiteKernel_mul_abs_bound (F K : FiniteKernel G) (M : ℝ)
    (hF : ∀ x, |F.coeff x| ≤ M) (hK : ∀ x, 0 ≤ K.coeff x)
    (hMass : kernelMass K = 1) (x : G) : |(F * K).coeff x| ≤ M := by
  have hu := finiteKernel_mul_le_mass F K M (fun y => (le_abs_self _).trans (hF y)) hK x
  have hl := finiteKernel_mul_le_mass (-F) K M (fun y => (neg_le_abs _).trans (hF y)) hK x
  rw [hMass, mul_one] at hu
  rw [hMass, mul_one, neg_mul, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at hl
  exact abs_le.mpr ⟨by linarith only [hl], hu⟩

end
end LeanPractice.PathOverlap.Internal
