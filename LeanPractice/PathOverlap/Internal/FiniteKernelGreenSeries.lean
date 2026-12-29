module

public import LeanPractice.PathOverlap.Internal.FiniteKernelGreenComparison
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! Scalar regularization of finite-kernel Green sums. Regrouping uses absolute
convergence and the fixed Mathlib sum APIs. The endpoint passage uses Tannery’s
theorem only for the separately summable scalar coefficient sequences. -/

open scoped BigOperators Topology
open Filter
namespace LeanPractice.PathOverlap.Internal
public section
variable {G : Type*} [AddCommGroup G]

theorem finiteKernel_regularized_summable (F P : FiniteKernel G)
    (hP : ∀ x, 0 ≤ P.coeff x) (hMass : kernelMass P = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => r ^ n * (F * P ^ n).coeff 0) := by
  obtain ⟨M, hM, hFM⟩ := finiteKernel_exists_abs_bound F
  have hgeo := summable_geometric_of_lt_one hr hr1
  apply (hgeo.mul_right M).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr n)]
  have h := finiteKernel_mul_abs_bound F (P ^ n) M hFM
    (finiteKernel_pow_nonneg P hP n) (by rw [map_pow, hMass, one_pow]) 0
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hr n)

theorem finiteKernel_regularized_double_summable (F P Q : FiniteKernel G)
    (hP : ∀ x, 0 ≤ P.coeff x) (hmP : kernelMass P = 1)
    (hQ : ∀ x, 0 ≤ Q.coeff x) (hmQ : kernelMass Q = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun p : ℕ × ℕ => r ^ (p.1 + p.2) * (F * P ^ p.1 * Q ^ p.2).coeff 0) := by
  obtain ⟨M, hM, hFM⟩ := finiteKernel_exists_abs_bound F
  have hgeo := summable_geometric_of_lt_one hr hr1
  have hg := (hgeo.mul_of_nonneg hgeo (fun n => pow_nonneg hr n) (fun n => pow_nonneg hr n)).mul_right M
  apply hg.of_norm_bounded
  intro p
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr _), ← pow_add]
  have h := finiteKernel_mul_abs_bound F (P ^ p.1 * Q ^ p.2) M hFM
    (finiteKernel_mul_nonneg _ _ (finiteKernel_pow_nonneg P hP _) (finiteKernel_pow_nonneg Q hQ _))
    (by rw [map_mul, map_pow, map_pow, hmP, hmQ, one_pow, one_pow, one_mul]) 0
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (pow_nonneg hr (p.1 + p.2))

theorem real_tsum_antidiagonal (f : ℕ × ℕ → ℝ) (hf : Summable f) :
    (∑' p : ℕ × ℕ, f p) = ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, f p := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hs : Summable (fun p : Σ n : ℕ, ↥(Finset.antidiagonal n) => f (p.2 : ℕ × ℕ)) :=
    e.summable_iff.mpr hf
  calc
    (∑' p : ℕ × ℕ, f p) =
        ∑' p : Σ n : ℕ, ↥(Finset.antidiagonal n), f (p.2 : ℕ × ℕ) := (e.tsum_eq f).symm
    _ = ∑' n : ℕ, ∑' p : ↥(Finset.antidiagonal n), f (p : ℕ × ℕ) :=
      hs.tsum_sigma' fun _ => (hasSum_fintype _).summable
    _ = ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, f p := by
      apply tsum_congr
      intro n
      rw [tsum_fintype]
      exact Finset.sum_finset_coe f (Finset.antidiagonal n)

theorem finiteKernel_pow_sub (P Q B : FiniteKernel G) (t : ℝ)
    (hPQ : P - Q = t • B) (n : ℕ) :
    P ^ (n + 1) - Q ^ (n + 1) =
      t • ∑ p ∈ Finset.antidiagonal n, B * P ^ p.1 * Q ^ p.2 := by
  classical
  have hgeom := (Commute.all P Q).mul_geom_sum₂ (n + 1)
  have hsum : (∑ k ∈ Finset.range (n + 1), P ^ k * Q ^ (n + 1 - 1 - k)) =
      ∑ p ∈ Finset.antidiagonal n, P ^ p.1 * Q ^ p.2 := by
    simpa only [Nat.add_sub_cancel] using
      (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P ^ a * Q ^ b) n).symm
  rw [hsum, hPQ, smul_mul_assoc, Finset.mul_sum] at hgeom
  simpa only [mul_assoc] using hgeom.symm

theorem finiteKernel_regularized_difference (F P Q B : FiniteKernel G)
    (hP : ∀ x, 0 ≤ P.coeff x) (hmP : kernelMass P = 1)
    (hQ : ∀ x, 0 ≤ Q.coeff x) (hmQ : kernelMass Q = 1)
    (r t : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hPQ : P - Q = t • B) :
    (∑' n : ℕ, r ^ n * (F * P ^ n).coeff 0) -
        (∑' n : ℕ, r ^ n * (F * Q ^ n).coeff 0) =
      (r * t) * ∑' p : ℕ × ℕ,
        r ^ (p.1 + p.2) * (F * B * P ^ p.1 * Q ^ p.2).coeff 0 := by
  classical
  have hSP := finiteKernel_regularized_summable F P hP hmP r hr hr1
  have hSQ := finiteKernel_regularized_summable F Q hQ hmQ r hr hr1
  have hD := finiteKernel_regularized_double_summable (F * B) P Q hP hmP hQ hmQ r hr hr1
  let a : ℕ → ℝ := fun n => r ^ n * ((F * P ^ n).coeff 0 - (F * Q ^ n).coeff 0)
  have ha : Summable a := by simpa only [a, mul_sub] using hSP.sub hSQ
  have hzero : a 0 = 0 := by simp only [a, pow_zero, mul_one, sub_self, mul_zero]
  have hshift : (∑' n : ℕ, a n) = ∑' n : ℕ, a (n + 1) := by
    simpa only [hzero, zero_add] using ha.tsum_eq_zero_add
  have hterm (n : ℕ) : a (n + 1) = (r * t) *
      ∑ p ∈ Finset.antidiagonal n,
        r ^ (p.1 + p.2) * (F * B * P ^ p.1 * Q ^ p.2).coeff 0 := by
    have h := congrArg (fun K : FiniteKernel G => (F * K).coeff 0)
      (finiteKernel_pow_sub P Q B t hPQ n)
    simp only [mul_sub, mul_smul_comm, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, mul_assoc] at h
    dsimp only [a]
    rw [h, pow_succ]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.mem_antidiagonal.mp hp
    rw [hp']
    ring
  calc
    _ = ∑' n : ℕ, a n := by rw [← hSP.tsum_sub hSQ]; simp only [a, mul_sub]
    _ = ∑' n : ℕ, a (n + 1) := hshift
    _ = ∑' n : ℕ, (r * t) * ∑ p ∈ Finset.antidiagonal n,
          r ^ (p.1 + p.2) * (F * B * P ^ p.1 * Q ^ p.2).coeff 0 := tsum_congr hterm
    _ = (r * t) * ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n,
          r ^ (p.1 + p.2) * (F * B * P ^ p.1 * Q ^ p.2).coeff 0 := tsum_mul_left
    _ = _ := congrArg (fun x : ℝ => (r * t) * x) (real_tsum_antidiagonal _ hD).symm

theorem finiteKernel_paired_term (F H : FiniteKernel G) (r : ℝ) (k : ℕ) :
    r ^ (2 * k) * (F * H ^ (2 * k)).coeff 0 +
      r ^ (2 * k + 1) * (F * H ^ (2 * k + 1)).coeff 0 =
        r ^ (2 * k) * (F * H ^ (2 * k) * (1 + r • H)).coeff 0 := by
  have he : (F * H ^ (2 * k) * (1 + r • H)).coeff 0 =
      (F * H ^ (2 * k)).coeff 0 + r * (F * H ^ (2 * k + 1)).coeff 0 := by
    rw [mul_add, mul_one, mul_smul_comm, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [pow_succ, mul_assoc]
  rw [he, pow_succ]
  ring

theorem finiteKernel_regularized_even_odd (F H : FiniteKernel G)
    (hH : ∀ x, 0 ≤ H.coeff x) (hmH : kernelMass H = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, r ^ n * (F * H ^ n).coeff 0) =
      ∑' k : ℕ, r ^ (2 * k) *
        (F * H ^ (2 * k) * (1 + r • H)).coeff 0 := by
  have hs := finiteKernel_regularized_summable F H hH hmH r hr hr1
  have he : Summable (fun k : ℕ => r ^ (2 * k) * (F * H ^ (2 * k)).coeff 0) :=
    hs.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : Summable (fun k : ℕ => r ^ (2 * k + 1) * (F * H ^ (2 * k + 1)).coeff 0) :=
    hs.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  calc
    _ = (∑' k : ℕ, r ^ (2 * k) * (F * H ^ (2 * k)).coeff 0) +
        (∑' k : ℕ, r ^ (2 * k + 1) * (F * H ^ (2 * k + 1)).coeff 0) :=
      (tsum_even_add_odd (f := fun n : ℕ => r ^ n * (F * H ^ n).coeff 0) he ho).symm
    _ = ∑' k : ℕ, (r ^ (2 * k) * (F * H ^ (2 * k)).coeff 0 +
        r ^ (2 * k + 1) * (F * H ^ (2 * k + 1)).coeff 0) := (he.tsum_add ho).symm
    _ = _ := tsum_congr (finiteKernel_paired_term F H r)

theorem finiteKernel_regularized_paired_summable (F H : FiniteKernel G)
    (hH : ∀ x, 0 ≤ H.coeff x) (hmH : kernelMass H = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => r ^ (2 * k) *
      (F * H ^ (2 * k) * (1 + r • H)).coeff 0) := by
  have hs := finiteKernel_regularized_summable F H hH hmH r hr hr1
  have he : Summable (fun k : ℕ => r ^ (2 * k) * (F * H ^ (2 * k)).coeff 0) :=
    hs.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : Summable (fun k : ℕ => r ^ (2 * k + 1) * (F * H ^ (2 * k + 1)).coeff 0) :=
    hs.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  exact (he.add ho).congr (finiteKernel_paired_term F H r)

theorem finiteKernel_squares_paired_nonneg {ι : Type*} (s : Finset ι)
    (f : ι → FiniteKernel G) (H : FiniteKernel G)
    (hH : ∀ x, 0 ≤ H.coeff x) (hmH : kernelMass H = 1)
    (hHs : kernelReflect H = H) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    0 ≤ (((∑ i ∈ s, f i * kernelReflect (f i)) * H ^ (2 * k)) * (1 + r • H)).coeff 0 := by
  classical
  rw [Finset.sum_mul, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_nonneg
  intro i _
  rw [kernel_square_mul_even (f i) H hHs k]
  have h := kernel_square_lazy_lower (f i * H ^ k) H hH hmH r hr
  have hc : 0 ≤ 1 - r + 2 * r * H.coeff 0 :=
    add_nonneg (sub_nonneg.mpr hr1) (mul_nonneg (mul_nonneg (by norm_num) hr) (hH 0))
  exact (mul_nonneg hc (kernel_square_coeff_zero_nonneg (f i * H ^ k))).trans h

theorem finiteKernel_squares_regularized_lower {ι : Type*} (s : Finset ι)
    (f : ι → FiniteKernel G) (H : FiniteKernel G)
    (hH : ∀ x, 0 ≤ H.coeff x) (hmH : kernelMass H = 1)
    (hHs : kernelReflect H = H) (r η : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hη : η ≤ H.coeff 0) :
    (1 - r + 2 * r * η) * (∑ i ∈ s, f i * kernelReflect (f i)).coeff 0 ≤
      ∑' n : ℕ, r ^ n * ((∑ i ∈ s, f i * kernelReflect (f i)) * H ^ n).coeff 0 := by
  classical
  let W := ∑ i ∈ s, f i * kernelReflect (f i)
  have hfirst : (1 - r + 2 * r * η) * W.coeff 0 ≤ (W * (1 + r • H)).coeff 0 := by
    dsimp only [W]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.mul_sum,
      Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_le_sum fun i _ => kernel_square_lazy_lower_eta (f i) H hH hmH r η hr hη
  have hpair := finiteKernel_regularized_paired_summable W H hH hmH r hr hr1
  have hn (k : ℕ) : 0 ≤ r ^ (2 * k) * (W * H ^ (2 * k) * (1 + r • H)).coeff 0 :=
    mul_nonneg (pow_nonneg hr _) (finiteKernel_squares_paired_nonneg s f H hH hmH hHs r hr hr1.le k)
  have hsum := hpair.sum_le_tsum ({0} : Finset ℕ) (fun k _ => hn k)
  simp only [Finset.sum_singleton, Nat.mul_zero, pow_zero, mul_one, one_mul] at hsum
  change (1 - r + 2 * r * η) * W.coeff 0 ≤ _
  rw [finiteKernel_regularized_even_odd W H hH hmH r hr hr1]
  exact hfirst.trans hsum

theorem finiteKernel_squares_regularized_nonneg {ι : Type*} (s : Finset ι)
    (f : ι → FiniteKernel G) (H : FiniteKernel G)
    (hH : ∀ x, 0 ≤ H.coeff x) (hmH : kernelMass H = 1)
    (hHs : kernelReflect H = H) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ ∑' n : ℕ, r ^ n * ((∑ i ∈ s, f i * kernelReflect (f i)) * H ^ n).coeff 0 := by
  rw [finiteKernel_regularized_even_odd _ H hH hmH r hr hr1]
  exact tsum_nonneg fun k => mul_nonneg (pow_nonneg hr _)
    (finiteKernel_squares_paired_nonneg s f H hH hmH hHs r hr hr1.le k)

theorem finiteKernel_sum_squares_mul_fourth_power {ι : Type*} (s : Finset ι)
    (f : ι → FiniteKernel G) (μ : FiniteKernel G) (hμs : kernelReflect μ = μ) (m : ℕ) :
    (∑ i ∈ s, f i * kernelReflect (f i)) * (μ ^ 4) ^ m =
      ∑ i ∈ s, (f i * μ ^ (2 * m)) * kernelReflect (f i * μ ^ (2 * m)) := by
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have he : (μ ^ 4) ^ m = μ ^ (2 * (2 * m)) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [he, kernel_square_mul_even (f i) μ hμs (2 * m)]

theorem finiteKernel_squares_regularized_double_lower {ι : Type*} (s : Finset ι)
    (f : ι → FiniteKernel G) (μ H : FiniteKernel G)
    (hμ : ∀ x, 0 ≤ μ.coeff x) (hmμ : kernelMass μ = 1) (hμs : kernelReflect μ = μ)
    (hH : ∀ x, 0 ≤ H.coeff x) (hmH : kernelMass H = 1) (hHs : kernelReflect H = H)
    (r η : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hη : η ≤ H.coeff 0) :
    (1 - r + 2 * r * η) * (∑ i ∈ s, f i * kernelReflect (f i)).coeff 0 ≤
      ∑' p : ℕ × ℕ, r ^ (p.1 + p.2) *
        ((∑ i ∈ s, f i * kernelReflect (f i)) * (μ ^ 4) ^ p.1 * H ^ p.2).coeff 0 := by
  classical
  let W := ∑ i ∈ s, f i * kernelReflect (f i)
  let b : ℕ → ℝ := fun m => ∑' n : ℕ, r ^ n * (W * (μ ^ 4) ^ m * H ^ n).coeff 0
  let D : ℕ × ℕ → ℝ := fun p => r ^ (p.1 + p.2) * (W * (μ ^ 4) ^ p.1 * H ^ p.2).coeff 0
  have hP : ∀ x, 0 ≤ (μ ^ 4).coeff x := finiteKernel_pow_nonneg μ hμ 4
  have hmP : kernelMass (μ ^ 4) = 1 := by rw [map_pow, hmμ, one_pow]
  have hD : Summable D := finiteKernel_regularized_double_summable W (μ ^ 4) H hP hmP hH hmH r hr hr1
  have hinner (m : ℕ) : Summable (fun n : ℕ => D (m, n)) := by
    have h := (finiteKernel_regularized_summable (W * (μ ^ 4) ^ m) H hH hmH r hr hr1).mul_left (r ^ m)
    simpa only [D, pow_add, mul_assoc] using h
  have heq (m : ℕ) : (∑' n : ℕ, D (m, n)) = r ^ m * b m := by
    dsimp only [D, b]
    simp only [pow_add, mul_assoc, tsum_mul_left]
  have houter : Summable (fun m : ℕ => r ^ m * b m) := hD.prod.congr heq
  have hbn (m : ℕ) : 0 ≤ b m := by
    dsimp only [b]
    rw [show W * (μ ^ 4) ^ m =
        ∑ i ∈ s, (f i * μ ^ (2 * m)) * kernelReflect (f i * μ ^ (2 * m)) from
      finiteKernel_sum_squares_mul_fourth_power s f μ hμs m]
    exact finiteKernel_squares_regularized_nonneg s (fun i => f i * μ ^ (2 * m)) H hH hmH hHs r hr hr1
  have hfirst := houter.sum_le_tsum ({0} : Finset ℕ) (fun m _ => mul_nonneg (pow_nonneg hr _) (hbn m))
  simp only [Finset.sum_singleton, pow_zero, one_mul] at hfirst
  have hb0 : (1 - r + 2 * r * η) * W.coeff 0 ≤ b 0 := by
    dsimp only [b]
    simp only [pow_zero, mul_one]
    exact finiteKernel_squares_regularized_lower s f H hH hmH hHs r η hr hr1 hη
  have hsum : (∑' p : ℕ × ℕ, D p) = ∑' m : ℕ, r ^ m * b m := by
    rw [hD.tsum_prod' hinner]
    exact tsum_congr heq
  change (1 - r + 2 * r * η) * W.coeff 0 ≤ ∑' p : ℕ × ℕ, D p
  rw [hsum]
  exact hb0.trans hfirst

theorem finiteKernel_regularized_deficit {ι : Type*} (s : Finset ι)
    (f : ι → FiniteKernel G) (F μ H B : FiniteKernel G)
    (hμ : ∀ x, 0 ≤ μ.coeff x) (hmμ : kernelMass μ = 1) (hμs : kernelReflect μ = μ)
    (hH : ∀ x, 0 ≤ H.coeff x) (hmH : kernelMass H = 1) (hHs : kernelReflect H = H)
    (r t η : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (ht : 0 ≤ t)
    (hη : η ≤ H.coeff 0) (hPQ : μ ^ 4 - H = t • B)
    (hFB : F * B = ∑ i ∈ s, f i * kernelReflect (f i)) :
    (r * t) * (1 - r + 2 * r * η) * (F * B).coeff 0 ≤
      (∑' n : ℕ, r ^ n * (F * (μ ^ 4) ^ n).coeff 0) -
        (∑' n : ℕ, r ^ n * (F * H ^ n).coeff 0) := by
  have hP := finiteKernel_pow_nonneg μ hμ 4
  have hmP : kernelMass (μ ^ 4) = 1 := by rw [map_pow, hmμ, one_pow]
  rw [finiteKernel_regularized_difference F (μ ^ 4) H B hP hmP hH hmH r t hr hr1 hPQ]
  have h := finiteKernel_squares_regularized_double_lower s f μ H hμ hmμ hμs hH hmH hHs r η hr hr1 hη
  rw [← hFB] at h
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (mul_nonneg hr ht)

omit [AddCommGroup G] in
theorem tendsto_regularized_real_tsum {α : Type*} {l : Filter α} (r : α → ℝ)
    (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1) (hr : Tendsto r l (𝓝 1))
    (a : ℕ → ℝ) (ha : Summable a) :
    Tendsto (fun x => ∑' n : ℕ, r x ^ n * a n) l (𝓝 (∑' n : ℕ, a n)) := by
  have habs : Summable (fun n => ‖a n‖) := by simpa only [Real.norm_eq_abs] using ha.abs
  apply tendsto_tsum_of_dominated_convergence habs
  · intro n
    simpa only [one_pow, one_mul] using (hr.pow n).mul_const (a n)
  · exact Eventually.of_forall fun x n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hr0 x) n)]
      have hp : r x ^ n ≤ 1 := pow_le_one₀ (hr0 x) (hr1 x)
      simpa only [one_mul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hp (abs_nonneg (a n))

omit [AddCommGroup G] in
theorem exists_green_regularization_sequence :
    ∃ r : ℕ → ℝ, (∀ n, (1 / 2 : ℝ) ≤ r n ∧ r n < 1) ∧ Tendsto r atTop (𝓝 1) := by
  let r : ℕ → ℝ := fun n => ((n : ℝ) + 1) / ((n : ℝ) + 2)
  refine ⟨r, fun n => ?_, ?_⟩
  · have hd : 0 < (n : ℝ) + 2 := by positivity
    dsimp only [r]
    constructor
    · apply (le_div_iff₀ hd).2
      nlinarith only [Nat.cast_nonneg (α := ℝ) n]
    · apply (div_lt_one hd).2
      linarith only
  · have h := (tendsto_add_atTop_iff_nat 1).2
      (tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1)
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h

theorem finiteKernel_regularized_add (F K H : FiniteKernel G)
    (hH : ∀ x, 0 ≤ H.coeff x) (hmH : kernelMass H = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, r ^ n * ((F + K) * H ^ n).coeff 0) =
      (∑' n : ℕ, r ^ n * (F * H ^ n).coeff 0) +
        (∑' n : ℕ, r ^ n * (K * H ^ n).coeff 0) := by
  have hF := finiteKernel_regularized_summable F H hH hmH r hr hr1
  have hK := finiteKernel_regularized_summable K H hH hmH r hr hr1
  simpa only [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add] using hF.tsum_add hK

theorem finiteKernel_regularized_sub (F K H : FiniteKernel G)
    (hH : ∀ x, 0 ≤ H.coeff x) (hmH : kernelMass H = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, r ^ n * ((F - K) * H ^ n).coeff 0) =
      (∑' n : ℕ, r ^ n * (F * H ^ n).coeff 0) -
        (∑' n : ℕ, r ^ n * (K * H ^ n).coeff 0) := by
  have hF := finiteKernel_regularized_summable F H hH hmH r hr hr1
  have hK := finiteKernel_regularized_summable K H hH hmH r hr hr1
  simpa only [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_sub] using hF.tsum_sub hK

theorem finiteKernel_regularized_smul (F H : FiniteKernel G) (r t : ℝ) :
    (∑' n : ℕ, r ^ n * ((t • F) * H ^ n).coeff 0) =
      t * (∑' n : ℕ, r ^ n * (F * H ^ n).coeff 0) := by
  simp only [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul, mul_left_comm _ t, tsum_mul_left]

theorem finiteKernel_regularized_recurrence (F H : FiniteKernel G)
    (hH : ∀ x, 0 ≤ H.coeff x) (hmH : kernelMass H = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, r ^ n * (F * H ^ n).coeff 0) =
      F.coeff 0 + r * (∑' n : ℕ, r ^ n * (F * H * H ^ n).coeff 0) := by
  have hs := finiteKernel_regularized_summable F H hH hmH r hr hr1
  rw [hs.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, one_mul]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_succ', ← mul_assoc]
  ring

theorem finiteKernel_regularized_green_order_identity (C U H B : FiniteKernel G)
    (hH : ∀ x, 0 ≤ H.coeff x) (hmH : kernelMass H = 1)
    (r t : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hUH : U - H = t • B) :
    (∑' n : ℕ, r ^ n * ((C + U) * H ^ n).coeff 0) -
        ((∑' n : ℕ, r ^ n * ((1 + C) * H ^ n).coeff 0) - 1) =
      (1 - r) * (∑' n : ℕ, r ^ n * (U * H ^ n).coeff 0) +
        (r * t) * (∑' n : ℕ, r ^ n * (B * H ^ n).coeff 0) := by
  have hdiff : (∑' n : ℕ, r ^ n * (U * H ^ n).coeff 0) -
      (∑' n : ℕ, r ^ n * (H * H ^ n).coeff 0) =
        t * (∑' n : ℕ, r ^ n * (B * H ^ n).coeff 0) := by
    rw [← finiteKernel_regularized_sub U H H hH hmH r hr hr1, hUH,
      finiteKernel_regularized_smul]
  have hrec : (∑' n : ℕ, r ^ n * ((1 : FiniteKernel G) * H ^ n).coeff 0) =
      1 + r * (∑' n : ℕ, r ^ n * (H * H ^ n).coeff 0) := by
    simpa only [one_mul, AddMonoidAlgebra.coeff_one_zero] using
      finiteKernel_regularized_recurrence (1 : FiniteKernel G) H hH hmH r hr hr1
  rw [finiteKernel_regularized_add C U H hH hmH r hr hr1,
    finiteKernel_regularized_add 1 C H hH hmH r hr hr1, hrec]
  linear_combination r * hdiff

end
end LeanPractice.PathOverlap.Internal
