module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalBlockProbability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Interval
public import LeanPractice.PathOverlap.Internal.RandomWalkBinomialBounds
public import LeanPractice.PathOverlap.Internal.WalkThreeStepBlock
public import LeanPractice.PathOverlap.Internal.FiniteKernelMixtures
public import LeanPractice.PathOverlap.WalkPinningRenewal
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal
public section

/-- A quantitative lower bound for the one-coordinate return coefficient. -/
theorem normalizedCentralBinomial_sq_ge (n : ℕ) :
    1 / (4 * (n : ℝ) + 1) ≤ normalizedCentralBinomial n ^ 2 := by
  induction n with
  | zero => norm_num [normalizedCentralBinomial_zero]
  | succ n ih =>
    rw [normalizedCentralBinomial_succ, mul_pow]
    calc
      _ ≤ (1 / (4 * (n : ℝ) + 1)) *
          ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 := by
        push_cast
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have h1 : 0 < 4 * (n : ℝ) + 1 := by positivity
        have h2 : 0 < (n : ℝ) + 1 := by positivity
        have h3 : 0 < 4 * ((n : ℝ) + 1) + 1 := by positivity
        field_simp
        nlinarith only [hn]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (sq_nonneg _)

/-- A polynomially weighted coefficient is controlled by the square root of the horizon. -/
theorem central_binomial_cube_weighted_le (k m : ℕ) (hkm : k ≤ m) :
    normalizedCentralBinomial (k / 2) ^ 3 *
      (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ 8 * Real.sqrt ((m : ℝ) + 1) := by
  let a := normalizedCentralBinomial (k / 2)
  let s : ℝ := (k / 2 : ℕ) + 1
  have ha : 0 ≤ a := normalizedCentralBinomial_nonneg _
  have hs : 0 < s := by dsimp only [s]; positivity
  have hsq : a ^ 2 * s ≤ 1 :=
    (le_div_iff₀ hs).mp (normalizedCentralBinomial_sq_le (k / 2))
  have hmul := mul_le_mul_of_nonneg_right hsq hs.le
  have has : a * s ≤ Real.sqrt s := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hmul]
  have hk1 : (k : ℝ) + 1 ≤ 2 * s := by
    dsimp only [s]
    exact_mod_cast (show k + 1 ≤ 2 * (k / 2 + 1) by omega)
  have hk2 : (k : ℝ) + 2 ≤ 4 * s := by
    dsimp only [s]
    exact_mod_cast (show k + 2 ≤ 4 * (k / 2 + 1) by omega)
  have hden : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ 8 * s ^ 2 := by
    have h := mul_le_mul hk1 hk2 (by positivity : 0 ≤ (k : ℝ) + 2) (by positivity : 0 ≤ 2 * s)
    nlinarith only [h]
  have hsm : s ≤ (m : ℝ) + 1 := by
    dsimp only [s]
    exact_mod_cast (show k / 2 + 1 ≤ m + 1 by omega)
  calc
    _ ≤ a ^ 3 * (8 * s ^ 2) := mul_le_mul_of_nonneg_left hden (pow_nonneg ha 3)
    _ = 8 * ((a ^ 2 * s) * (a * s)) := by ring
    _ ≤ 8 * (1 * Real.sqrt s) := mul_le_mul_of_nonneg_left
      (mul_le_mul hsq has (mul_nonneg ha hs.le) (by norm_num)) (by norm_num)
    _ ≤ _ := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsm) (by norm_num)

/-- The finite binomial weights have total mass one. -/
theorem finite_binomial_weight_mass (q : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), binomialWeight q k m) = 1 := by
  calc
    _ = ∑ k ∈ Finset.range (m + 1), q ^ k * (1 - q) ^ (m - k) * (m.choose k : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      unfold binomialWeight
      ring
    _ = (q + (1 - q)) ^ m := (add_pow q (1 - q) m).symm
    _ = 1 := by rw [show q + (1 - q) = 1 by ring, one_pow]

/-- Shifting two binomial indices extracts a reciprocal second factorial moment. -/
theorem binomial_weight_shift_two (q : ℝ) (hq : 0 < q) (k m : ℕ) :
    (((m : ℝ) + 1) * ((m : ℝ) + 2)) *
      (binomialWeight q k m / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
        binomialWeight q (k + 2) (m + 2) / q ^ 2 := by
  have h1 : ((m : ℝ) + 1) * (m.choose k : ℝ) =
      ((m + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m k
  have h2 : ((m : ℝ) + 2) * ((m + 1).choose (k + 1) : ℝ) =
      ((m + 2).choose (k + 2) : ℝ) * ((k : ℝ) + 2) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (m + 1) (k + 1)
  have hc : ((m : ℝ) + 1) * ((m : ℝ) + 2) * (m.choose k : ℝ) =
      ((m + 2).choose (k + 2) : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
    calc
      _ = ((m : ℝ) + 2) * (((m : ℝ) + 1) * (m.choose k : ℝ)) := by ring
      _ = (((m : ℝ) + 2) * ((m + 1).choose (k + 1) : ℝ)) * ((k : ℝ) + 1) := by rw [h1]; ring
      _ = _ := by rw [h2]; ring
  unfold binomialWeight
  rw [pow_add, Nat.add_sub_add_right]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hq.ne', hk1, hk2]
  linear_combination hc * (1 - q) ^ (m - k)

/-- A reciprocal factorial moment follows from the finite binomial mass identity. -/
theorem finite_binomial_reciprocal_second (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      binomialWeight q k m / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤
        (1 / q ^ 2) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  have hs : (∑ k ∈ Finset.range (m + 1), binomialWeight q (k + 2) (m + 2)) ≤ 1 := by
    rw [← finite_binomial_weight_mass q (m + 2)]
    apply Finset.sum_le_sum_of_injOn (fun k : ℕ => k + 2)
    · intro a _ b _ he
      exact Nat.add_right_cancel he
    · intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      simp only [Finset.mem_range] at hk ⊢
      omega
    · intro k _
      exact le_rfl
    · intro k _ _
      exact binomialWeight_nonneg q hq0.le hq1 _ _
  have he : (((m : ℝ) + 1) * ((m : ℝ) + 2)) *
      (∑ k ∈ Finset.range (m + 1),
        binomialWeight q k m / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
        (∑ k ∈ Finset.range (m + 1), binomialWeight q (k + 2) (m + 2)) / q ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun k _ => binomial_weight_shift_two q hq0 k m)
  have hb := div_le_div_of_nonneg_right hs (sq_nonneg q)
  rw [← he] at hb
  apply (le_div_iff₀ (by positivity : 0 < ((m : ℝ) + 1) * ((m : ℝ) + 2))).mpr
  simpa only [mul_comm] using hb

/-- The mixture used in the walk proof has the required quantitative decay. -/
theorem finite_binomial_central_cube_le (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      binomialWeight q k m * normalizedCentralBinomial (k / 2) ^ 3) ≤
      8 * Real.sqrt ((m : ℝ) + 1) *
        ((1 / q ^ 2) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
  calc
    _ ≤ ∑ k ∈ Finset.range (m + 1), binomialWeight q k m *
        (8 * Real.sqrt ((m : ℝ) + 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
      apply mul_le_mul_of_nonneg_left _ (binomialWeight_nonneg q hq0.le hq1 k m)
      exact (le_div_iff₀ (by positivity : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2))).mpr
        (central_binomial_cube_weighted_le k m hkm)
    _ = (8 * Real.sqrt ((m : ℝ) + 1)) *
        (∑ k ∈ Finset.range (m + 1), binomialWeight q k m /
          (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (finite_binomial_reciprocal_second q hq0 hq1 m)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- A quantitative return/transition bound for the actual three-dimensional walk. -/
theorem three_dimensional_walk_kernel_upper (n : ℕ) (x : LatticeSite 3) :
    (simpleWalkKernel (by decide : 0 < 3) ^ n).coeff x ≤
      162 * Real.sqrt (((n / 3 : ℕ) : ℝ) + 1) /
        ((((n / 3 : ℕ) : ℝ) + 1) * (((n / 3 : ℕ) : ℝ) + 2)) := by
  let μ := simpleWalkKernel (by decide : 0 < 3)
  let ν := embeddedThreeCoordinateKernel (by decide : 3 ≤ 3)
  let q : ℝ := 6 / (3 : ℝ) ^ 3
  let ρ : FiniteKernel (LatticeSite 3) := μ ^ 3 - q • ν
  have hq0 : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hμ : ∀ y, 0 ≤ μ.coeff y := simpleWalkKernel_nonneg _
  have hmμ : kernelMass μ = 1 := simpleWalkKernel_mass _
  have hρ : ∀ y, 0 ≤ ρ.coeff y := by
    intro y
    exact sub_nonneg.mpr (simpleWalkKernel_cube_dominates (by decide : 3 ≤ 3) y)
  have hmρ : kernelMass ρ = 1 - q := by
    dsimp only [ρ]
    rw [map_sub, map_pow, hmμ, kernelMass_smul, embeddedThreeCoordinateKernel_mass]
    ring
  have hblock : μ ^ 3 = q • ν + ρ := by dsimp only [ρ]; abel
  have hμ3 (m : ℕ) (y : LatticeSite 3) :
      (μ ^ (3 * m)).coeff y ≤ 162 * Real.sqrt ((m : ℝ) + 1) /
        (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
    rw [pow_mul, hblock]
    have h := (finiteKernel_binomial_mixture_le ν ρ q hq0.le hρ hmρ
      (fun k => normalizedCentralBinomial (k / 2) ^ 3)
      (embeddedThreeCoordinateKernel_pow_le (by decide : 3 ≤ 3)) m y).trans
        (finite_binomial_central_cube_le q hq0 hq1.le m)
    convert h using 1; dsimp only [q]; norm_num; ring
  have hn : n = 3 * (n / 3) + n % 3 := by omega
  change (μ ^ n).coeff x ≤ _
  conv_lhs => rw [hn, pow_add]
  have h := finiteKernel_mul_le_mass (μ ^ (3 * (n / 3))) (μ ^ (n % 3))
    (162 * Real.sqrt (((n / 3 : ℕ) : ℝ) + 1) /
      ((((n / 3 : ℕ) : ℝ) + 1) * (((n / 3 : ℕ) : ℝ) + 2)))
    (hμ3 (n / 3)) (finiteKernel_pow_nonneg μ hμ (n % 3)) x
  simpa only [map_pow, hmμ, one_pow, mul_one] using h

/-- The corresponding actual positive-time collision probability bound. -/
theorem three_dimensional_collision_upper (n : ℕ) :
    walkCollisionProbability (by decide : 0 < 3) n ≤
      162 * Real.sqrt ((((2 * n) / 3 : ℕ) : ℝ) + 1) /
        (((((2 * n) / 3 : ℕ) : ℝ) + 1) * ((((2 * n) / 3 : ℕ) : ℝ) + 2)) := by
  rw [walkCollisionProbability_eq_return_coeff]
  exact three_dimensional_walk_kernel_upper (2 * n) 0

theorem normalizedCentralBinomial_antitone : Antitone normalizedCentralBinomial := by
  apply antitone_nat_of_succ_le
  intro n
  rw [normalizedCentralBinomial_succ]
  have hr : (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1)) ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 2 * ((n : ℝ) + 1))).mpr
    linarith
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hr (normalizedCentralBinomial_nonneg n)

/-- With even coordinate counts, one midpoint term gives a return coefficient lower bound. -/
theorem three_axis_powers_return_ge (c : Fin 3 → ℕ) (n : ℕ)
    (he : ∀ i, Even (c i)) (hc : ∀ i, c i / 2 ≤ n) :
    normalizedCentralBinomial n ^ 3 ≤
      (∏ i : Fin 3, (axisKernel i : FiniteKernel (LatticeSite 3)) ^ c i).coeff 0 := by
  let R : (i : Fin 3) → Fin (c i + 1) := fun i =>
    ⟨c i / 2, Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩
  have hexp : (∏ i : Fin 3, (axisKernel i : FiniteKernel (LatticeSite 3)) ^ c i) =
      ∑ r : (i : Fin 3) → Fin (c i + 1),
        AddMonoidAlgebra.single (fun i => 2 * (r i : ℤ) - (c i : ℤ))
          (∏ i : Fin 3, ((c i).choose (r i : ℕ) : ℝ) / 2 ^ c i) := by
    simp_rw [axisKernel_pow]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [AddMonoidAlgebra.prod_single]
    congr 1
    ext j
    simp only [Finset.sum_apply, Pi.single_apply]
    simp
  have hz : (fun i => 2 * (R i : ℤ) - (c i : ℤ)) = (0 : LatticeSite 3) := by
    funext i
    obtain ⟨b, hb⟩ := he i
    dsimp only [R, Pi.zero_apply]
    omega
  have hcoef (i : Fin 3) : ((c i).choose (R i : ℕ) : ℝ) / 2 ^ c i =
      normalizedCentralBinomial (c i / 2) := by
    obtain ⟨b, hb⟩ := he i
    have hi : c i = 2 * (c i / 2) := by omega
    change ((c i).choose (c i / 2) : ℝ) / 2 ^ c i = _
    rw [hi]
    simp only [normalizedCentralBinomial, Nat.centralBinom, pow_mul]
    norm_num
  have hnonneg (r : (i : Fin 3) → Fin (c i + 1)) :
      0 ≤ (AddMonoidAlgebra.single (fun i => 2 * (r i : ℤ) - (c i : ℤ))
        (∏ i : Fin 3, ((c i).choose (r i : ℕ) : ℝ) / 2 ^ c i) :
          FiniteKernel (LatticeSite 3)).coeff 0 := by
    exact finiteKernel_single_nonneg _ (Finset.prod_nonneg (fun i _ =>
      div_nonneg (Nat.cast_nonneg _) (by positivity))) _
  rw [hexp, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  calc
    _ = ∏ _i : Fin 3, normalizedCentralBinomial n := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin 3, normalizedCentralBinomial (c i / 2) :=
      Finset.prod_le_prod₀ (fun _ _ => normalizedCentralBinomial_nonneg n)
        (fun i _ => normalizedCentralBinomial_antitone (hc i))
    _ = (AddMonoidAlgebra.single (fun i => 2 * (R i : ℤ) - (c i : ℤ))
        (∏ i : Fin 3, ((c i).choose (R i : ℕ) : ℝ) / 2 ^ c i) :
          FiniteKernel (LatticeSite 3)).coeff 0 := by
      rw [hz]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      exact Finset.prod_congr rfl (fun i _ => (hcoef i).symm)
    _ ≤ _ := Finset.single_le_sum (fun r _ => hnonneg r) (Finset.mem_univ R)

/-- Grouping the chosen axes records their multiplicities without changing the kernel. -/
theorem axis_word_product_grouped (n : ℕ) (a : Fin n → Fin 3) :
    (∏ j : Fin n, (axisKernel (a j) : FiniteKernel (LatticeSite 3))) =
      ∏ i : Fin 3, (axisKernel i : FiniteKernel (LatticeSite 3)) ^
        ((Finset.univ : Finset (Fin n)).filter (fun j => a j = i)).card := by
  have h := Finset.prod_fiberwise_of_maps_to'
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin 3)))
    (g := a) (fun _ _ => Finset.mem_univ _)
    (fun i => (axisKernel i : FiniteKernel (LatticeSite 3)))
  simpa only [Finset.prod_const] using h.symm

/-- Equal parity classes of two axis words give a quantitative return coefficient. -/
theorem axis_word_pair_return_ge (n : ℕ) (a b : Fin n → Fin 3)
    (hp : ∀ i : Fin 3,
      ((Finset.univ : Finset (Fin n)).filter (fun j => a j = i)).card % 2 =
      ((Finset.univ : Finset (Fin n)).filter (fun j => b j = i)).card % 2) :
    normalizedCentralBinomial n ^ 3 ≤
      ((∏ j : Fin n, (axisKernel (a j) : FiniteKernel (LatticeSite 3))) *
        (∏ j : Fin n, (axisKernel (b j) : FiniteKernel (LatticeSite 3)))).coeff 0 := by
  rw [axis_word_product_grouped, axis_word_product_grouped, ← Finset.prod_mul_distrib]
  simp_rw [← pow_add]
  apply three_axis_powers_return_ge
  · intro i
    apply Nat.even_iff.mpr
    have h := hp i
    omega
  · intro i
    have ha := Finset.card_le_card ((Finset.univ : Finset (Fin n)).filter_subset (fun j => a j = i))
    have hb := Finset.card_le_card ((Finset.univ : Finset (Fin n)).filter_subset (fun j => b j = i))
    simp only [Finset.card_univ, Fintype.card_fin] at ha hb
    omega

/-- Finite Cauchy--Schwarz bounds the number of equal-class pairs from below. -/
theorem finite_equal_class_pairs {W T : Type*} [Fintype W] [Fintype T] (f : W → T) :
    (Fintype.card W : ℝ) ^ 2 ≤ (Fintype.card T : ℝ) *
      (∑ u : W, ∑ v : W, if f u = f v then (1 : ℝ) else 0) := by
  let c (t : T) : ℝ := ∑ u : W, if f u = t then 1 else 0
  have hsum : (∑ t : T, c t) = Fintype.card W := by
    dsimp only [c]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  have hct (t : T) : c t ^ 2 = ∑ u : W, if f u = t then c t else 0 := by
    rw [pow_two]
    change c t * (∑ u : W, if f u = t then (1 : ℝ) else 0) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : f u = t <;> simp only [h, ite_true, ite_false, mul_one, mul_zero]
  have hsq : (∑ t : T, c t ^ 2) =
      ∑ u : W, ∑ v : W, if f u = f v then (1 : ℝ) else 0 := by
    simp_rw [hct]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    apply Finset.sum_congr rfl
    intro u _
    exact Finset.sum_congr rfl (fun v _ => by simp only [eq_comm])
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : T => (1 : ℝ)) c
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, hsum, hsq] using h

/-- Apply the class-pair bound before specializing its finite carriers. -/
theorem finite_equal_class_pair_weighted {W T : Type*} [Fintype W] [Fintype T]
    (f : W → T) (C : ℝ) (hC : 0 ≤ C) (H : W → W → ℝ)
    (hpoint : ∀ u v, C * (if f u = f v then (1 : ℝ) else 0) ≤ H u v) :
    C * (Fintype.card W : ℝ) ^ 2 ≤ (Fintype.card T : ℝ) *
      (∑ u : W, ∑ v : W, H u v) := by
  classical
  have hp := mul_le_mul_of_nonneg_left (finite_equal_class_pairs f) hC
  have hs : C * (∑ u : W, ∑ v : W, if f u = f v then (1 : ℝ) else 0) ≤
      ∑ u : W, ∑ v : W, H u v := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun v _ => hpoint u v)
  calc
    _ ≤ C * ((Fintype.card T : ℝ) *
        (∑ u : W, ∑ v : W, if f u = f v then (1 : ℝ) else 0)) := hp
    _ = (Fintype.card T : ℝ) *
        (C * (∑ u : W, ∑ v : W, if f u = f v then (1 : ℝ) else 0)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)

/-- Resolve the simple walk into its uniformly chosen coordinate words. -/
theorem simple_walk_axis_expansion (n : ℕ) :
    simpleWalkKernel (by decide : 0 < 3) ^ n =
      (1 / (3 : ℝ)) ^ n •
        ∑ a : Fin n → Fin 3, ∏ j : Fin n,
          (axisKernel (a j) : FiniteKernel (LatticeSite 3)) := by
  rw [simpleWalkKernel, smul_pow, Fintype.sum_pow]
  norm_num

/-- Return at time 2n has a positive lower bound from the eight parity classes. -/
theorem three_dimensional_walk_return_lower (n : ℕ) :
    normalizedCentralBinomial n ^ 3 / 8 ≤
      (simpleWalkKernel (by decide : 0 < 3) ^ (2 * n)).coeff 0 := by
  classical
  let W := Fin n → Fin 3
  let f (a : W) (i : Fin 3) : Fin 2 :=
    ⟨((Finset.univ : Finset (Fin n)).filter (fun j => a j = i)).card % 2,
      Nat.mod_lt _ (by norm_num)⟩
  let H (a b : W) : ℝ :=
    ((∏ j : Fin n, (axisKernel (a j) : FiniteKernel (LatticeSite 3))) *
      (∏ j : Fin n, (axisKernel (b j) : FiniteKernel (LatticeSite 3)))).coeff 0
  have hpoint (a b : W) :
      normalizedCentralBinomial n ^ 3 *
        (@ite ℝ (f a = f b) (Classical.propDecidable (f a = f b)) 1 0) ≤ H a b := by
    by_cases h : f a = f b
    · rw [ite_eq_left h, mul_one]
      apply axis_word_pair_return_ge n a b
      intro i
      exact congrArg (fun r : Fin 2 => r.val) (congrFun h i)
    · rw [ite_eq_right h, mul_zero]
      exact finiteKernel_mul_nonneg _ _
        (finiteKernel_prod_nonneg Finset.univ _ (fun j _ => axisKernel_nonneg (a j)))
        (finiteKernel_prod_nonneg Finset.univ _ (fun j _ => axisKernel_nonneg (b j))) 0
  have hcardW : (Fintype.card W : ℝ) = 3 ^ n := by
    simp only [W, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hcardT : (Fintype.card (Fin 3 → Fin 2) : ℝ) = 8 := by
    norm_num [Fintype.card_fun]
  have hclasses := finite_equal_class_pair_weighted f (normalizedCentralBinomial n ^ 3)
    (pow_nonneg (normalizedCentralBinomial_nonneg n) 3) H hpoint
  rw [hcardW, hcardT] at hclasses
  have hsum : normalizedCentralBinomial n ^ 3 * ((3 : ℝ) ^ n) ^ 2 / 8 ≤
      ∑ a : W, ∑ b : W, H a b := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
    exact hclasses.trans_eq (mul_comm _ _)
  have hexp : (simpleWalkKernel (by decide : 0 < 3) ^ (2 * n)).coeff 0 =
      ((1 / (3 : ℝ)) ^ n) ^ 2 * (∑ a : W, ∑ b : W, H a b) := by
    rw [show 2 * n = n + n by omega, pow_add, simple_walk_axis_expansion]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      Finset.sum_mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, pow_two]
    rfl
  rw [hexp]
  have hscaled := mul_le_mul_of_nonneg_left hsum (sq_nonneg ((1 / (3 : ℝ)) ^ n))
  have he : ((1 / (3 : ℝ)) ^ n) ^ 2 *
      (normalizedCentralBinomial n ^ 3 * ((3 : ℝ) ^ n) ^ 2 / 8) =
      normalizedCentralBinomial n ^ 3 / 8 := by
    rw [one_div, inv_pow]
    field_simp
  rwa [he] at hscaled

theorem three_dimensional_collision_lower (n : ℕ) :
    normalizedCentralBinomial n ^ 3 / 8 ≤ walkCollisionProbability (by decide : 0 < 3) n := by
  rw [walkCollisionProbability_eq_return_coeff]
  exact three_dimensional_walk_return_lower n

/-- A convenient positive-time scale for the actual collision coefficients. -/
theorem three_dimensional_collision_lower_weighted (n : ℕ) :
    1 ≤ 64 * walkCollisionProbability (by decide : 0 < 3) n *
      (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by
  let a := normalizedCentralBinomial n
  let t : ℝ := (n : ℝ) + 1
  let r := Real.sqrt t
  have ha : 0 ≤ a := normalizedCentralBinomial_nonneg n
  have ht : 0 < t := by dsimp only [t]; positivity
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrs : r ^ 2 = t := Real.sq_sqrt ht.le
  have hsq : 1 ≤ a ^ 2 * (4 * (n : ℝ) + 1) :=
    (div_le_iff₀ (by positivity : 0 < 4 * (n : ℝ) + 1)).mp
      (normalizedCentralBinomial_sq_ge n)
  have hsq' : 1 ≤ (2 * a * r) ^ 2 := by
    have he : (2 * a * r) ^ 2 = 4 * a ^ 2 * t := by rw [mul_pow, mul_pow, hrs]; ring
    rw [he]
    dsimp only [t]
    nlinarith only [hsq, sq_nonneg a]
  have hbase : 1 ≤ 2 * a * r := by
    have hn : 0 ≤ 2 * a * r := by positivity
    nlinarith only [hsq', hn]
  have hcub : 1 ≤ (2 * a * r) ^ 3 := one_le_pow₀ hbase
  have he : (2 * a * r) ^ 3 = 8 * a ^ 3 * (t * r) := by
    calc
      _ = 8 * a ^ 3 * (r ^ 2 * r) := by ring
      _ = _ := by rw [hrs]
  rw [he] at hcub
  have hp := three_dimensional_collision_lower n
  change a ^ 3 / 8 ≤ _ at hp
  have hp' : a ^ 3 ≤ 8 * walkCollisionProbability (by decide : 0 < 3) n :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mp hp |>.trans_eq (mul_comm _ _)
  calc
    _ ≤ 8 * a ^ 3 * (t * r) := hcub
    _ ≤ 8 * (8 * walkCollisionProbability (by decide : 0 < 3) n) * (t * r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' (by norm_num))
        (mul_nonneg ht.le hr)
    _ = _ := by ring

/-- The walk upper estimate in the same scale, with an intentionally loose constant. -/
theorem three_dimensional_collision_upper_weighted (n : ℕ) :
    walkCollisionProbability (by decide : 0 < 3) n *
      (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) ≤ 1458 := by
  let x : ℝ := (((2 * n) / 3 : ℕ) : ℝ) + 1
  let t : ℝ := (n : ℝ) + 1
  have hx : 0 < x := by dsimp only [x]; positivity
  have ht : 0 < t := by dsimp only [t]; positivity
  have htx : t ≤ 3 * x := by
    have hn : n + 1 ≤ 3 * ((2 * n) / 3 + 1) := by omega
    dsimp only [t, x]
    exact_mod_cast hn
  have hroot : Real.sqrt t ≤ 3 * Real.sqrt x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hx.le]
    nlinarith only [htx, hx.le]
  have hp0 : 0 ≤ walkCollisionProbability (by decide : 0 < 3) n := by
    rw [walkCollisionProbability_eq_return_coeff]
    exact finiteKernel_pow_nonneg _ (simpleWalkKernel_nonneg _) _ _
  have hp := three_dimensional_collision_upper n
  change walkCollisionProbability (by decide : 0 < 3) n ≤
    162 * Real.sqrt x / (x * ((((2 * n) / 3 : ℕ) : ℝ) + 2)) at hp
  have hxe : ((((2 * n) / 3 : ℕ) : ℝ) + 2) = x + 1 := by dsimp only [x]; ring
  rw [hxe] at hp
  have hscale : walkCollisionProbability (by decide : 0 < 3) n * (x * Real.sqrt x) ≤ 162 := by
    calc
      _ ≤ (162 * Real.sqrt x / (x * (x + 1))) * (x * Real.sqrt x) :=
        mul_le_mul_of_nonneg_right hp (mul_nonneg hx.le (Real.sqrt_nonneg _))
      _ = 162 * x / (x + 1) := by
        have hx1 : x + 1 ≠ 0 := by positivity
        field_simp
        nlinarith only [Real.sq_sqrt hx.le]
      _ ≤ 162 := (div_le_iff₀ (by positivity : 0 < x + 1)).mpr (by linarith)
  calc
    _ ≤ walkCollisionProbability (by decide : 0 < 3) n *
        ((3 * x) * (3 * Real.sqrt x)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul htx hroot (Real.sqrt_nonneg _) (by positivity)) hp0
    _ = 9 * (walkCollisionProbability (by decide : 0 < 3) n * (x * Real.sqrt x)) := by ring
    _ ≤ 9 * 162 := mul_le_mul_of_nonneg_left hscale (by norm_num)
    _ = _ := by norm_num

/-- The real sum of the positive-gap terms after age a. Under summability this is
its strict tail, and the value at zero is the total positive-gap mass. -/
@[expose] noncomputable def renewalGapTail (K : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑' n : ℕ, K (a + n + 1)

theorem renewalGapTail_summable (K : ℕ → ℝ)
    (hK : Summable (fun n : ℕ => K (n + 1))) (a : ℕ) :
    Summable (fun n : ℕ => K (a + n + 1)) := by
  simpa only [Nat.add_assoc, Nat.add_comm a] using (summable_nat_add_iff a).mpr hK

theorem renewalGapTail_nonneg (K : ℕ → ℝ) (hK : ∀ n, 0 < n → 0 ≤ K n) (a : ℕ) :
    0 ≤ renewalGapTail K a :=
  tsum_nonneg (fun n => hK _ (by omega))

theorem renewalGapTail_step (K : ℕ → ℝ)
    (hK : Summable (fun n : ℕ => K (n + 1))) (a : ℕ) :
    renewalGapTail K a = K (a + 1) + renewalGapTail K (a + 1) := by
  have h := (renewalGapTail_summable K hK a).tsum_eq_zero_add
  simpa only [renewalGapTail, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

theorem renewalGapTail_split (K : ℕ → ℝ)
    (hK : Summable (fun n : ℕ => K (n + 1))) (a b : ℕ) :
    renewalGapTail K a =
      (∑ r ∈ Finset.range b, K (a + r + 1)) + renewalGapTail K (a + b) := by
  have h := (renewalGapTail_summable K hK a).sum_add_tsum_nat_add b
  simpa only [renewalGapTail, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h.symm

theorem renewalGapTail_pos (K : ℕ → ℝ)
    (hK : ∀ n, 0 < n → 0 < K n)
    (hs : Summable (fun n : ℕ => K (n + 1))) (a : ℕ) :
    0 < renewalGapTail K a := by
  rw [renewalGapTail_step K hs a]
  exact add_pos_of_pos_of_nonneg (hK _ (by omega))
    (renewalGapTail_nonneg K (fun n hn => (hK n hn).le) _)

theorem renewalGapTail_antitone (K : ℕ → ℝ)
    (hK : ∀ n, 0 < n → 0 ≤ K n)
    (hs : Summable (fun n : ℕ => K (n + 1))) : Antitone (renewalGapTail K) := by
  apply antitone_nat_of_succ_le
  intro a
  rw [renewalGapTail_step K hs a]
  exact le_add_of_nonneg_left (hK _ (by omega))

/-- The same normalized gap law as the frozen block-probability definition, on natural times. -/
@[expose] noncomputable def threeDimensionalRenewalGap (n : ℕ) : ℝ :=
  walkCollisionProbability (by decide : 0 < 3) n /
    (walkCollisionGreenFunction (by decide : 0 < 3)).toReal

theorem threeDimensionalRenewalGap_pos (n : ℕ) (hn : 0 < n) :
    0 < threeDimensionalRenewalGap n :=
  walkPinningRenewalKernel_pos (by decide) (by decide) ⟨n, hn⟩

theorem threeDimensionalRenewalGap_summable :
    Summable (fun n : ℕ => threeDimensionalRenewalGap (n + 1)) :=
  summable_pnat_iff_summable_succ.mp (walkPinningRenewalKernel_summable (by decide) (by decide))

theorem threeDimensionalRenewalGap_tail_zero :
    renewalGapTail threeDimensionalRenewalGap 0 = 1 := by
  simp only [renewalGapTail, Nat.zero_add]
  rw [← tsum_pnat_eq_tsum_succ]
  exact tsum_walkPinningRenewalKernel (by decide) (by decide)

/-- Summing one dyadic-length interval gives a quantitative strict-tail lower bound. -/
theorem renewalGapTail_lower_weighted (K : ℕ → ℝ)
    (hK : ∀ n, 0 < n → 0 ≤ K n)
    (hs : Summable (fun n : ℕ => K (n + 1))) (D : ℝ) (hD : 0 < D)
    (hlower : ∀ n, 0 < n → 1 ≤ D * K n * (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)))
    (a : ℕ) :
    1 ≤ 4 * D * renewalGapTail K a * Real.sqrt ((a : ℝ) + 1) := by
  let t : ℝ := (a : ℝ) + 1
  have ht : 0 < t := by dsimp only [t]; positivity
  have hpoint (r : ℕ) (hr : r ∈ Finset.range (a + 1)) :
      1 / t ≤ 4 * D * K (a + r + 1) * Real.sqrt t := by
    have hr' := Finset.mem_range.mp hr
    have hn : 0 < a + r + 1 := by omega
    have hnt : ((a + r + 1 : ℕ) : ℝ) + 1 ≤ 2 * t := by
      dsimp only [t]
      push_cast
      exact_mod_cast (show a + r + 1 + 1 ≤ 2 * (a + 1) by omega)
    have hroot : Real.sqrt (((a + r + 1 : ℕ) : ℝ) + 1) ≤ 2 * Real.sqrt t := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt ht.le]
      nlinarith only [hnt, ht.le]
    apply (div_le_iff₀ ht).mpr
    calc
      _ ≤ D * K (a + r + 1) *
          ((((a + r + 1 : ℕ) : ℝ) + 1) * Real.sqrt (((a + r + 1 : ℕ) : ℝ) + 1)) := hlower _ hn
      _ ≤ D * K (a + r + 1) * ((2 * t) * (2 * Real.sqrt t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hnt hroot (Real.sqrt_nonneg _) (by positivity))
          (mul_nonneg hD.le (hK _ hn))
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (s := Finset.range (a + 1)) hpoint
  have he : (∑ _r ∈ Finset.range (a + 1), 1 / t) = 1 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    change t * (1 / t) = 1
    exact mul_one_div_cancel ht.ne'
  rw [he] at hsum
  have hfinite : (∑ r ∈ Finset.range (a + 1), K (a + r + 1)) ≤ renewalGapTail K a := by
    rw [renewalGapTail_split K hs a (a + 1)]
    exact le_add_of_nonneg_right (renewalGapTail_nonneg K hK _)
  calc
    _ ≤ ∑ r ∈ Finset.range (a + 1), 4 * D * K (a + r + 1) * Real.sqrt t := hsum
    _ = (4 * D * (∑ r ∈ Finset.range (a + 1), K (a + r + 1))) * Real.sqrt t := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfinite (by positivity)) (Real.sqrt_nonneg _)

/-- A polynomial-square-root comparison used for a jump over whole blocks. -/
theorem mul_sqrt_scale_le {x y t : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) (ht : 0 ≤ t)
    (hxy : x * y ≤ 2 * t) :
    x * y * Real.sqrt x * Real.sqrt y ≤ 4 * t * Real.sqrt t := by
  have hr : Real.sqrt x * Real.sqrt y ≤ 2 * Real.sqrt t := by
    rw [← Real.sqrt_mul hx]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt ht]
    linarith only [hxy, ht]
  calc
    _ = (x * y) * (Real.sqrt x * Real.sqrt y) := by ring
    _ ≤ (2 * t) * (2 * Real.sqrt t) :=
      mul_le_mul hxy hr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by ring

/-- A block numerator has the expected uniform decay as soon as it skips at least one block. -/
theorem renewal_block_numerator_upper (K : ℕ → ℝ)
    (hK : ∀ n, 0 < n → 0 ≤ K n) (U : ℝ)
    (hupper : ∀ n, 0 < n → K n * (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) ≤ U)
    (a g L : ℕ) (hg : 2 ≤ g) (hL : 0 < L) :
    ((∑ r ∈ Finset.range L, K (a + (g - 1) * L + r + 1)) *
      ((g : ℝ) * Real.sqrt g)) * Real.sqrt L ≤ 4 * U := by
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hpoint (r : ℕ) (_hr : r ∈ Finset.range L) :
      K (a + (g - 1) * L + r + 1) *
        (((g : ℝ) * Real.sqrt g) * Real.sqrt L) ≤ 4 * U / L := by
    let n := a + (g - 1) * L + r + 1
    have hn : 0 < n := by dsimp only [n]; omega
    have hgn : g * L ≤ 2 * (n + 1) := by
      calc
        _ ≤ (2 * (g - 1)) * L := Nat.mul_le_mul_right L (by omega)
        _ = 2 * ((g - 1) * L) := Nat.mul_assoc _ _ _
        _ ≤ _ := by dsimp only [n]; omega
    have hscale : (g : ℝ) * L * Real.sqrt g * Real.sqrt L ≤
        4 * ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) := by
      apply mul_sqrt_scale_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
      exact_mod_cast hgn
    apply (le_div_iff₀ hLr).mpr
    calc
      _ = K n * ((g : ℝ) * L * Real.sqrt g * Real.sqrt L) := by ring
      _ ≤ K n * (4 * ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hscale (hK _ hn)
      _ = 4 * (K n * (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))) := by ring
      _ ≤ 4 * U := mul_le_mul_of_nonneg_left (hupper n hn) (by norm_num)
  calc
    _ = ∑ r ∈ Finset.range L, K (a + (g - 1) * L + r + 1) *
        (((g : ℝ) * Real.sqrt g) * Real.sqrt L) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
    _ ≤ ∑ _r ∈ Finset.range L, 4 * U / L := Finset.sum_le_sum hpoint
    _ = 4 * U := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_div_cancel₀ (4 * U) hLr.ne'

/-- Quantitative control of the conditional next-occupied-block numerator. -/
theorem renewal_block_numerator_le_tail (K : ℕ → ℝ)
    (hK : ∀ n, 0 < n → 0 ≤ K n)
    (hs : Summable (fun n : ℕ => K (n + 1))) (D U : ℝ) (hD : 0 < D)
    (_hU : 0 ≤ U)
    (hlower : ∀ n, 0 < n → 1 ≤ D * K n * (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)))
    (hupper : ∀ n, 0 < n → K n * (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) ≤ U)
    (a g L : ℕ) (ha : a < L) (hg : 2 ≤ g) :
    (∑ r ∈ Finset.range L, K (a + (g - 1) * L + r + 1)) *
      ((g : ℝ) * Real.sqrt g) ≤ 16 * D * U * renewalGapTail K a := by
  let S := ∑ r ∈ Finset.range L, K (a + (g - 1) * L + r + 1)
  let V := S * ((g : ℝ) * Real.sqrt g)
  have hV : 0 ≤ V := by
    exact mul_nonneg (Finset.sum_nonneg (fun r _ => hK _ (by omega))) (by positivity)
  have hT := renewalGapTail_nonneg K hK a
  have hl := renewalGapTail_lower_weighted K hK hs D hD hlower a
  have hl' : 1 ≤ 4 * D * renewalGapTail K a * Real.sqrt L :=
    hl.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast (show a + 1 ≤ L by omega)))
      (by positivity))
  have hu : V * Real.sqrt L ≤ 4 * U :=
    renewal_block_numerator_upper K hK U hupper a g L (by omega) (by omega)
  calc
    _ = V * 1 := (mul_one _).symm
    _ ≤ V * (4 * D * renewalGapTail K a * Real.sqrt L) :=
      mul_le_mul_of_nonneg_left hl' hV
    _ = (4 * D * renewalGapTail K a) * (V * Real.sqrt L) := by ring
    _ ≤ (4 * D * renewalGapTail K a) * (4 * U) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

/-- The square-root decay is stronger than the exponent required by the source. -/
theorem reciprocal_mul_sqrt_le_rpow (g : ℕ) (hg : 0 < g) :
    1 / ((g : ℝ) * Real.sqrt g) ≤ (g : ℝ) ^ (-(7 / 5 : ℝ)) := by
  have hgr : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have he : (g : ℝ) * Real.sqrt g = (g : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      _ = (g : ℝ) ^ (1 : ℝ) * (g : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = (g : ℝ) ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add hgr _ _).symm
      _ = _ := by norm_num
  rw [he, one_div, ← Real.rpow_neg hgr.le]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hg) (by norm_num)

/-- A uniform bound for the conditional location of the next occupied block. -/
theorem renewal_next_occupied_block_bound (K : ℕ → ℝ)
    (hK : ∀ n, 0 < n → 0 < K n)
    (hs : Summable (fun n : ℕ => K (n + 1))) (D U : ℝ) (hD : 0 < D)
    (hU : 0 ≤ U)
    (hlower : ∀ n, 0 < n → 1 ≤ D * K n * (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)))
    (hupper : ∀ n, 0 < n → K n * (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) ≤ U)
    (a g L : ℕ) (ha : a < L) (hg : 0 < g) :
    (∑ r ∈ Finset.range L, K (a + (g - 1) * L + r + 1)) / renewalGapTail K a ≤
      (16 * D * U + 1) * (g : ℝ) ^ (-(7 / 5 : ℝ)) := by
  have hKn : ∀ n, 0 < n → 0 ≤ K n := fun n hn => (hK n hn).le
  have hT : 0 < renewalGapTail K a := renewalGapTail_pos K hK hs a
  have hcoef : 0 ≤ 16 * D * U := by positivity
  by_cases hg1 : g = 1
  · subst g
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.cast_one, Real.one_rpow, mul_one]
    have hsum : (∑ r ∈ Finset.range L, K (a + r + 1)) ≤ renewalGapTail K a := by
      rw [renewalGapTail_split K hs a L]
      exact le_add_of_nonneg_right (renewalGapTail_nonneg K hKn _)
    have hdiv : (∑ r ∈ Finset.range L, K (a + r + 1)) / renewalGapTail K a ≤ 1 :=
      (div_le_one hT).mpr hsum
    exact hdiv.trans (le_add_of_nonneg_left hcoef)
  · have hg2 : 2 ≤ g := by omega
    have hgr : (0 : ℝ) < g := Nat.cast_pos.mpr hg
    have hden : 0 < (g : ℝ) * Real.sqrt g := mul_pos hgr (Real.sqrt_pos.mpr hgr)
    have hnum := renewal_block_numerator_le_tail K hKn hs D U hD hU hlower hupper a g L ha hg2
    have hdiv : (∑ r ∈ Finset.range L, K (a + (g - 1) * L + r + 1)) / renewalGapTail K a ≤
        (16 * D * U) / ((g : ℝ) * Real.sqrt g) := by
      apply (div_le_div_iff₀ hT hden).mpr
      simpa only [mul_assoc] using hnum
    calc
      _ ≤ (16 * D * U) / ((g : ℝ) * Real.sqrt g) := hdiv
      _ = (16 * D * U) * (1 / ((g : ℝ) * Real.sqrt g)) := by ring
      _ ≤ (16 * D * U) * (g : ℝ) ^ (-(7 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left (reciprocal_mul_sqrt_le_rpow g hg) hcoef
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num))
        (Real.rpow_nonneg hgr.le _)

/-- The actual three-dimensional renewal law satisfies the uniform row estimate. -/
theorem three_dimensional_next_occupied_block_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ a g L : ℕ, a < L → 0 < g →
      (∑ r ∈ Finset.range L, threeDimensionalRenewalGap (a + (g - 1) * L + r + 1)) /
        renewalGapTail threeDimensionalRenewalGap a ≤
          C * (g : ℝ) ^ (-(7 / 5 : ℝ)) := by
  let G := (walkCollisionGreenFunction (by decide : 0 < 3)).toReal
  have hG : 0 < G := walkCollisionGreenFunction_toReal_pos (by decide) (by decide)
  let D : ℝ := 64 * G
  let U : ℝ := 1458 / G
  have hD : 0 < D := by dsimp only [D]; positivity
  have hU : 0 < U := by dsimp only [U]; positivity
  have hlower (n : ℕ) (_hn : 0 < n) :
      1 ≤ D * threeDimensionalRenewalGap n * (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by
    have he : D * threeDimensionalRenewalGap n = 64 * walkCollisionProbability (by decide : 0 < 3) n := by
      change (64 * G) * (walkCollisionProbability (by decide : 0 < 3) n / G) = _
      field_simp [hG.ne']
    rw [he]
    exact three_dimensional_collision_lower_weighted n
  have hupper (n : ℕ) (_hn : 0 < n) :
      threeDimensionalRenewalGap n * (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) ≤ U := by
    dsimp only [threeDimensionalRenewalGap, U]
    change (walkCollisionProbability (by decide : 0 < 3) n / G) * _ ≤ 1458 / G
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (three_dimensional_collision_upper_weighted n) hG.le
  refine ⟨16 * D * U + 1, by positivity, ?_⟩
  intro a g L ha hg
  exact renewal_next_occupied_block_bound threeDimensionalRenewalGap
    threeDimensionalRenewalGap_pos threeDimensionalRenewalGap_summable
    D U hD hU.le hlower hupper a g L ha hg

end
end LeanPractice.PathOverlap.Providers
