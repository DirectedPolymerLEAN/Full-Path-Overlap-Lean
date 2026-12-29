module

public import LeanPractice.PathOverlap.WalkPinningRenewal
public import LeanPractice.PathOverlap.Internal.SimpleWalkHeatKernel.BinomialMoments
public import LeanPractice.PathOverlap.Internal.SimpleWalkHeatKernel.CoordinateProduct
import Mathlib.Tactic

/-!
Pointwise upper bounds for the actual nearest-neighbor simple walk. The proof
uses finite coordinate-product mixtures, so it includes the periodic walk.
Every constant is allowed to depend on the fixed positive dimension.
-/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

theorem simpleWalkKernel_pow_le_dimension_block {d : ℕ} (hd : 0 < d)
    (n : ℕ) (x : LatticeSite d) :
    (simpleWalkKernel hd ^ n).coeff x ≤
      ((2 * ((d : ℝ) + 1)) ^ d / (((1 / (d : ℝ)) ^ d) ^ d)) *
        Real.rpow (((n / d : ℕ) : ℝ) + 1) (-(d : ℝ) / 2) := by
  let μ := simpleWalkKernel hd
  let ν := coordinateProductKernel d
  let q : ℝ := (1 / (d : ℝ)) ^ d
  let ρ : FiniteKernel (LatticeSite d) := μ ^ d - q • ν
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hq0 : 0 < q := by dsimp only [q]; positivity
  have hq1 : q ≤ 1 := by
    dsimp only [q]
    exact pow_le_one₀ (by positivity) ((div_le_one hdR).2 hd1)
  have hμ : ∀ y, 0 ≤ μ.coeff y := simpleWalkKernel_nonneg hd
  have hmμ : kernelMass μ = 1 := simpleWalkKernel_mass hd
  have hρ : ∀ y, 0 ≤ ρ.coeff y := by
    intro y
    exact sub_nonneg.mpr (simpleWalkKernel_dimension_block_dominates hd y)
  have hmρ : kernelMass ρ = 1 - q := by
    dsimp only [ρ]
    rw [map_sub, map_pow, hmμ, kernelMass_smul, coordinateProductKernel_mass]
    ring
  have hblock : μ ^ d = q • ν + ρ := by dsimp only [ρ]; abel
  have hμd (m : ℕ) (y : LatticeSite d) :
      (μ ^ (d * m)).coeff y ≤
        ((2 * ((d : ℝ) + 1)) ^ d / q ^ d) *
          Real.rpow ((m : ℝ) + 1) (-(d : ℝ) / 2) := by
    rw [pow_mul, hblock]
    exact (finiteKernel_binomial_mixture_le ν ρ q hq0.le hρ hmρ
      (fun k => normalizedCentralBinomial (k / 2) ^ d)
      (coordinateProductKernel_pow_le d) m y).trans
        (sum_binomialWeight_central_power_le q hq0 hq1 m d)
  have hn : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
  change (μ ^ n).coeff x ≤ _
  conv_lhs => rw [hn, pow_add]
  have h := finiteKernel_mul_le_mass (μ ^ (d * (n / d))) (μ ^ (n % d))
    (((2 * ((d : ℝ) + 1)) ^ d / q ^ d) *
      Real.rpow (((n / d : ℕ) : ℝ) + 1) (-(d : ℝ) / 2))
    (hμd (n / d)) (finiteKernel_pow_nonneg μ hμ (n % d)) x
  simpa only [map_pow, hmμ, one_pow, mul_one] using h

/-- A fixed positive dimension admits a pointwise heat-kernel upper bound at
every positive time and every lattice site. -/
theorem simple_walk_transition_probability_upper {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ x : LatticeSite d,
      simpleWalkTransitionProbability hd n x ≤
        C * Real.rpow (n : ℝ) (-(d : ℝ) / 2) := by
  let A : ℝ := (2 * ((d : ℝ) + 1)) ^ d / (((1 / (d : ℝ)) ^ d) ^ d)
  let e : ℝ := -(d : ℝ) / 2
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hA : 0 < A := by dsimp only [A]; positivity
  have hde : 0 < Real.rpow (d : ℝ) e := Real.rpow_pos_of_pos hdR e
  refine ⟨A / Real.rpow (d : ℝ) e, div_pos hA hde, ?_⟩
  intro n hn x
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv : (n : ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hdR).2
    have hNat : n ≤ d * (n / d + 1) := by
      have hmod := Nat.mod_lt n hd
      have heq := Nat.div_add_mod n d
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hR : (n : ℝ) ≤ (d : ℝ) * (((n / d : ℕ) : ℝ) + 1) := by
      exact_mod_cast hNat
    simpa only [mul_comm] using hR
  have he : e ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num)
  have hpow : Real.rpow (((n / d : ℕ) : ℝ) + 1) e ≤ Real.rpow ((n : ℝ) / d) e := by
    exact Real.rpow_le_rpow_of_nonpos (div_pos hnR hdR) hdiv he
  rw [simpleWalkTransitionProbability_eq_coeff]
  calc
    _ ≤ A * Real.rpow (((n / d : ℕ) : ℝ) + 1) e :=
      simpleWalkKernel_pow_le_dimension_block hd n x
    _ ≤ A * Real.rpow ((n : ℝ) / d) e := mul_le_mul_of_nonneg_left hpow hA.le
    _ = (A / Real.rpow (d : ℝ) e) * Real.rpow (n : ℝ) e := by
      change A * (((n : ℝ) / d) ^ e) = (A / ((d : ℝ) ^ e)) * ((n : ℝ) ^ e)
      rw [Real.div_rpow hnR.le hdR.le]
      ring

/-- The same fixed-dimension bound after taking a nonnegative real power. -/
theorem simple_walk_transition_probability_rpow_upper {d : ℕ} (hd : 0 < d)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ x : LatticeSite d,
      Real.rpow (simpleWalkTransitionProbability hd n x) γ ≤
        C * Real.rpow (n : ℝ) (-(d : ℝ) * γ / 2) := by
  obtain ⟨C, hC, hbound⟩ := simple_walk_transition_probability_upper hd
  refine ⟨Real.rpow C γ, Real.rpow_pos_of_pos hC γ, ?_⟩
  intro n hn x
  have hp := Real.rpow_le_rpow (simpleWalkTransitionProbability_nonneg hd n x)
    (hbound n hn x) hγ
  change (simpleWalkTransitionProbability hd n x) ^ γ ≤
    (C * ((n : ℝ) ^ (-(d : ℝ) / 2))) ^ γ at hp
  change (simpleWalkTransitionProbability hd n x) ^ γ ≤
    (C ^ γ) * ((n : ℝ) ^ (-(d : ℝ) * γ / 2))
  calc
    _ ≤ (C * ((n : ℝ) ^ (-(d : ℝ) / 2))) ^ γ := hp
    _ = (C ^ γ) * (((n : ℝ) ^ (-(d : ℝ) / 2)) ^ γ) :=
      Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = (C ^ γ) * ((n : ℝ) ^ ((-(d : ℝ) / 2) * γ)) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    _ = _ := by rw [show (-(d : ℝ) / 2) * γ = -(d : ℝ) * γ / 2 by ring]

end
end LeanPractice.PathOverlap.Internal
