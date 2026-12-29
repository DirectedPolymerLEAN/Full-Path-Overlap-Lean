module

public import LeanPractice.PathOverlap.WalkPinningRenewal
public import LeanPractice.PathOverlap.Internal.DefectiveConvolution
import Mathlib.Tactic

/-!
# Convergence of constrained walk-pinning moments

The argument combines summability estimates with bounds proved separately
for each range of dimensions.
-/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal
public section

/-- Every finite average of a nonnegative power of the constrained function is nonnegative. -/
theorem average_constrained_rpow_nonneg {d : ℕ} (hd : 0 < d) (h γ : ℝ) (N : ℕ) :
    0 ≤ (∑ s : WalkSteps d N, (walkPinningConstrainedPartitionFunction hd h s) ^ γ) /
      (2 * (d : ℝ)) ^ N := by
  apply div_nonneg
  · exact Finset.sum_nonneg (fun s _ => Real.rpow_nonneg
      (walkPinningConstrainedPartitionFunction_pos hd h s).le γ)
  · positivity

/-- Averaging preserves the matching-suffix lower bound after a positive real power. -/
theorem average_constrained_prefix_rpow_le {d M N : ℕ} (hd : 0 < d)
    (hMN : M ≤ N) (h : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (Real.exp (h * ((N - M : ℕ) : ℝ)) / (2 * (d : ℝ)) ^ (N - M)) ^ γ *
      ((∑ s : WalkSteps d M, (walkPinningConstrainedPartitionFunction hd h s) ^ γ) /
        (2 * (d : ℝ)) ^ M) ≤
      (∑ s : WalkSteps d N, (walkPinningConstrainedPartitionFunction hd h s) ^ γ) /
        (2 * (d : ℝ)) ^ N := by
  let c : ℝ := Real.exp (h * ((N - M : ℕ) : ℝ)) / (2 * (d : ℝ)) ^ (N - M)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hpt (s : WalkSteps d N) :
      c ^ γ * (walkPinningConstrainedPartitionFunction hd h
        (fun j : Fin M => s (Fin.castLE hMN j))) ^ γ ≤
      (walkPinningConstrainedPartitionFunction hd h s) ^ γ := by
    rw [← Real.mul_rpow hc (walkPinningConstrainedPartitionFunction_pos hd h _).le]
    exact Real.rpow_le_rpow (mul_nonneg hc (walkPinningConstrainedPartitionFunction_pos hd h _).le)
      (walkPinningConstrainedPartitionFunction_prefix_ge hd hMN h s) hγ.le
  calc
    _ = c ^ γ * ((∑ s : WalkSteps d N,
        (walkPinningConstrainedPartitionFunction hd h
          (fun j : Fin M => s (Fin.castLE hMN j))) ^ γ) / (2 * (d : ℝ)) ^ N) := by
      rw [average_walk_prefix_le hd hMN
        (fun a : WalkSteps d M => (walkPinningConstrainedPartitionFunction hd h a) ^ γ)]
    _ = (∑ s : WalkSteps d N, c ^ γ *
        (walkPinningConstrainedPartitionFunction hd h
          (fun j : Fin M => s (Fin.castLE hMN j))) ^ γ) / (2 * (d : ℝ)) ^ N := by
      rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right (Finset.sum_le_sum (fun s _ => hpt s))
      (pow_nonneg (by positivity) N)

/-- A summable sequence of constrained moments at block endpoints gives
summability at every positive physical horizon; the reward can be any real number. -/
theorem summable_constrained_rpow_of_block_endpoints {d : ℕ} (hd : 0 < d)
    (h : ℝ) {γ : ℝ} (hγ : 0 < γ) (L : ℕ) (hL : 0 < L)
    (hblocks : Summable (fun m : ℕ =>
      (∑ s : WalkSteps d ((m + 1) * L),
        (walkPinningConstrainedPartitionFunction hd h s) ^ γ) /
        (2 * (d : ℝ)) ^ ((m + 1) * L))) :
    Summable (fun n : ℕ+ =>
      (∑ s : WalkSteps d (n : ℕ), (walkPinningConstrainedPartitionFunction hd h s) ^ γ) /
        (2 * (d : ℝ)) ^ (n : ℕ)) := by
  let a (n : ℕ) : ℝ :=
    (∑ s : WalkSteps d n, (walkPinningConstrainedPartitionFunction hd h s) ^ γ) /
      (2 * (d : ℝ)) ^ n
  let c (r : ℕ) : ℝ :=
    (Real.exp (h * (r : ℝ)) / (2 * (d : ℝ)) ^ r) ^ γ
  have hc (r : ℕ) : 0 < c r := by dsimp only [c]; positivity
  let C : ℝ := ∑ r ∈ Finset.range (L + 1), (c r)⁻¹
  have hC : 0 ≤ C := Finset.sum_nonneg (fun r _ => (inv_pos.mpr (hc r)).le)
  have ha (n : ℕ) : 0 ≤ a n := average_constrained_rpow_nonneg hd h γ n
  have hbound (n : ℕ) : a n ≤ C * a ((n / L + 1) * L) := by
    let N := (n / L + 1) * L
    have hdiv := Nat.mod_add_div n L
    rw [Nat.mul_comm L (n / L)] at hdiv
    have hmod := Nat.mod_lt n hL
    have hnN : n ≤ N := by dsimp only [N]; rw [Nat.add_mul, one_mul]; omega
    have hgap : N - n ≤ L := by dsimp only [N]; rw [Nat.add_mul, one_mul]; omega
    have hp : c (N - n) * a n ≤ a N :=
      average_constrained_prefix_rpow_le hd hnN h hγ
    have hp' : a n ≤ (c (N - n))⁻¹ * a N := by
      calc
        _ = (c (N - n))⁻¹ * (c (N - n) * a n) := by rw [← mul_assoc, inv_mul_cancel₀ (hc _).ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (inv_pos.mpr (hc _)).le
    exact hp'.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun r _ => (inv_pos.mpr (hc r)).le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hgap))) (ha N))
  have hs : Summable a := summable_of_block_endpoint_bound a ha L hL C hC hblocks hbound
  exact summable_pnat_iff_summable_nat.mpr hs

/-- Summability of constrained fractional moments bounds the free-end moments.
This is a conditional assembly lemma; it does not establish the summability hypothesis. -/
theorem uniform_free_moments_of_summable_constrained {d : ℕ} (hd : 0 < d)
    {h γ : ℝ} (hh : 0 ≤ h) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hs : Summable (fun n : ℕ+ =>
      (∑ s : WalkSteps d (n : ℕ), Real.rpow (walkPinningConstrainedPartitionFunction hd h s) γ) /
        (2 * (d : ℝ)) ^ (n : ℕ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (∑ s : WalkSteps d N, Real.rpow (walkPinningPartitionFunction hd h s) γ) /
        (2 * (d : ℝ)) ^ N ≤ C := by
  let a (n : ℕ+) : ℝ :=
    (∑ s : WalkSteps d (n : ℕ), (walkPinningConstrainedPartitionFunction hd h s) ^ γ) /
      (2 * (d : ℝ)) ^ (n : ℕ)
  have ha (n : ℕ+) : 0 ≤ a n := average_constrained_rpow_nonneg hd h γ n
  have hs' : Summable a := by simpa only [Real.rpow_eq_pow] using hs
  have hk : 0 ≤ (1 - Real.exp (-h)) ^ γ :=
    Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh))) γ
  refine ⟨1 + (1 - Real.exp (-h)) ^ γ * (∑' n, a n),
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk (tsum_nonneg ha)), ?_⟩
  intro N
  have hi : (∑ k : ↥(Finset.Icc (1 : ℕ) N),
      (∑ s : WalkSteps d k.val, (walkPinningConstrainedPartitionFunction hd h s) ^ γ) /
        (2 * (d : ℝ)) ^ k.val) ≤ ∑' n, a n := by
    let e (k : ↥(Finset.Icc (1 : ℕ) N)) : ℕ+ :=
      ⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1⟩
    have he : Function.Injective e := by
      intro i j hij
      have hh : i.val = j.val := congrArg (fun n : ℕ+ => n.val) hij
      exact Subtype.ext hh
    have him : (∑ n ∈ Finset.univ.image e, a n) = ∑ k, a (e k) :=
      Finset.sum_image (fun i _ j _ hij => he hij)
    change (∑ k, a (e k)) ≤ ∑' n, a n
    rw [← him]
    exact hs'.sum_le_tsum _ (fun n _ => ha n)
  simp only [Real.rpow_eq_pow]
  exact (average_walkPinningPartitionFunction_rpow_le hd hh hγ hγ1).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hk))

/-- Summability at one reward transfers to every smaller reward, with the same exponent. -/
theorem summable_constrained_rpow_mono {d : ℕ} (hd : 0 < d)
    {h h' γ : ℝ} (hh : h ≤ h') (hγ : 0 ≤ γ)
    (hs : Summable (fun n : ℕ+ =>
      (∑ s : WalkSteps d (n : ℕ), Real.rpow (walkPinningConstrainedPartitionFunction hd h' s) γ) /
        (2 * (d : ℝ)) ^ (n : ℕ))) :
    Summable (fun n : ℕ+ =>
      (∑ s : WalkSteps d (n : ℕ), Real.rpow (walkPinningConstrainedPartitionFunction hd h s) γ) /
        (2 * (d : ℝ)) ^ (n : ℕ)) := by
  apply hs.of_nonneg_of_le
  · intro n
    simpa only [Real.rpow_eq_pow] using average_constrained_rpow_nonneg hd h γ n
  · intro n
    apply div_le_div_of_nonneg_right _ (pow_nonneg (by positivity) _)
    apply Finset.sum_le_sum
    intro s _
    exact Real.rpow_le_rpow (walkPinningConstrainedPartitionFunction_pos hd h s).le
      (walkPinningConstrainedPartitionFunction_mono_reward hd s hh) hγ

end
end LeanPractice.PathOverlap.Internal
