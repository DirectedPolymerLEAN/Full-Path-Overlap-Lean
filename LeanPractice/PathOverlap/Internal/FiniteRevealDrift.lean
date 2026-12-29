module

public import LeanPractice.PathOverlap.Internal.FiniteRevealPotential
import Mathlib.Tactic

/-! Exact row identities and the deterministic error from an upper cutoff. -/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal
public section
variable {G : Type*} [AddCommGroup G]

theorem kernelEnergy_sum_distinct_single {ι : Type*} (s : Finset ι) (x : ι → G)
    (hx : Set.InjOn x (s : Set ι)) (t : ι → ℝ) :
    kernelEnergy (∑ i ∈ s, AddMonoidAlgebra.single (x i) (t i)) = ∑ i ∈ s, t i ^ 2 := by
  classical
  rw [kernelEnergy, kernelPairing_sum_left]
  apply Finset.sum_congr rfl
  intro i hi
  rw [kernelPairing_sum_right, Finset.sum_eq_single i]
  · simp only [kernelPairing_single_right, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, ← pow_two]
  · intro j hj hji
    rw [kernelPairing_single_right]
    have hne : x i ≠ x j := fun h => hji (hx hj hi h.symm)
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hne, mul_zero]
  · intro hni
    exact (hni hi).elim

theorem finite_reveal_profile_sum (z : ℕ → FiniteKernel G) (x : ℕ → G) (t : ℕ → ℝ) (m : ℕ)
    (hupdate : ∀ i < m, z (i + 1) = z i + AddMonoidAlgebra.single (x i) (t i)) :
    z m - z 0 = ∑ i ∈ Finset.range m, AddMonoidAlgebra.single (x i) (t i) := by
  have h (n : ℕ) (hn : n ≤ m) : z n - z 0 =
      ∑ i ∈ Finset.range n, AddMonoidAlgebra.single (x i) (t i) := by
    induction n with
    | zero => simp only [sub_self, Finset.range_zero, Finset.sum_empty]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih (by omega), hupdate n (by omega)]
      abel
  exact h m le_rfl

theorem finite_reveal_energy (z : ℕ → FiniteKernel G) (x : ℕ → G) (t : ℕ → ℝ) (m : ℕ)
    (hx : Set.InjOn x (Finset.range m : Set ℕ))
    (hupdate : ∀ i < m, z (i + 1) = z i + AddMonoidAlgebra.single (x i) (t i)) :
    kernelEnergy (z m - z 0) = ∑ i ∈ Finset.range m, t i ^ 2 := by
  rw [finite_reveal_profile_sum z x t m hupdate]
  exact kernelEnergy_sum_distinct_single (Finset.range m) x hx t

theorem kernelPairing_double_add_le_energy (K a δ : FiniteKernel G)
    (hK : ∀ y, 0 ≤ K.coeff y) (ha : ∀ y, 0 ≤ a.coeff y) :
    kernelPairing (K * (a + (a + δ))) a ≤ kernelMass K * (4 * kernelEnergy a + kernelEnergy δ) := by
  have h := revealCoefficient_sum_le_energy K a δ a.coeff.support
    (fun _ => a + (a + δ)) hK ha (fun _ h => h) (fun _ _ _ => le_rfl)
  rw [← kernelPairing_eq_sum_of_support_subset a (K * (a + (a + δ))) a.coeff.support
    (fun _ h => h)] at h
  exact h

theorem revealCoefficient_sequence_sum_le_energy [DecidableEq G] (K a δ : FiniteKernel G)
    (m : ℕ) (x : ℕ → G) (z : ℕ → FiniteKernel G)
    (hx : Set.InjOn x (Finset.range m : Set ℕ))
    (hs : a.coeff.support ⊆ (Finset.range m).image x)
    (hK : ∀ y, 0 ≤ K.coeff y) (ha : ∀ y, 0 ≤ a.coeff y)
    (hz : ∀ i < m, ∀ y, (z i).coeff y ≤ (a + (a + δ)).coeff y) :
    (∑ i ∈ Finset.range m, a.coeff (x i) * (K * z i).coeff (x i)) ≤
      kernelMass K * (4 * kernelEnergy a + kernelEnergy δ) := by
  classical
  calc
    _ ≤ ∑ i ∈ Finset.range m, a.coeff (x i) * (K * (a + (a + δ))).coeff (x i) := by
      exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
        (finiteKernel_mul_mono_left K (z i) (a + (a + δ)) hK
          (hz i (Finset.mem_range.mp hi)) (x i)) (ha (x i)))
    _ = kernelPairing (K * (a + (a + δ))) a := by
      rw [kernelPairing_eq_sum_of_support_subset a (K * (a + (a + δ))) _ hs,
        Finset.sum_image hx]
    _ ≤ _ := kernelPairing_double_add_le_energy K a δ hK ha

theorem upper_cutoff_drift_loss (A V b g r M ε L B : ℝ)
    (hA : 0 ≤ A) (hV : 0 ≤ V) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hb : b ≤ M * (4 * A + V)) (hε : 8 * M * r ≤ ε)
    (hB : g * V + L - 2 * r * b ≤ B) :
    (g - ε) * V - ε * A + L ≤ B := by
  have hMr := mul_nonneg hM hr
  have hVε : 2 * M * r ≤ ε := by nlinarith only [hε, hMr]
  have hAε := mul_le_mul_of_nonneg_right hε hA
  have hVε' := mul_le_mul_of_nonneg_right hVε hV
  have hb' := mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr)
  nlinarith only [hB, hAε, hVε', hb']

theorem finite_reveal_upper_cutoff_drift [DecidableEq G]
    (K a : FiniteKernel G) (m : ℕ) (x : ℕ → G) (z : ℕ → FiniteKernel G)
    (ξ q : ℕ → ℝ) (r ε : ℝ)
    (hx : Set.InjOn x (Finset.range m : Set ℕ))
    (hs : a.coeff.support ⊆ (Finset.range m).image x)
    (hK : ∀ y, 0 ≤ K.coeff y) (hKs : kernelReflect K = K)
    (ha : ∀ y, 0 ≤ a.coeff y)
    (hz : ∀ i < m, ∀ y, 0 ≤ (z i).coeff y)
    (hstart : z 0 = a)
    (hupdate : ∀ i < m, z (i + 1) =
      z i + AddMonoidAlgebra.single (x i) (a.coeff (x i) * ξ i))
    (henv : ∀ i < m, ∀ y, (z i).coeff y ≤ (a + z m).coeff y)
    (hq : ∀ i < m, q i - r ≤ ξ i) (hr : 0 ≤ r) (hε : 8 * kernelMass K * r ≤ ε) :
    (K.coeff 0 - ε) * (∑ i ∈ Finset.range m, (a.coeff (x i) * ξ i) ^ 2) -
        ε * kernelEnergy a +
        2 * (∑ i ∈ Finset.range m, (a.coeff (x i) * (K * z i).coeff (x i)) * q i) ≤
      kernelPotential K (z m) - kernelPotential K a := by
  have he := finite_reveal_energy z x (fun i => a.coeff (x i) * ξ i) m hx hupdate
  rw [hstart] at he
  have henv' : ∀ i < m, ∀ y, (z i).coeff y ≤ (a + (a + (z m - a))).coeff y := by
    have h : a + (a + (z m - a)) = a + z m := by abel
    rw [h]
    exact henv
  have hb := revealCoefficient_sequence_sum_le_energy K a (z m - a) m x z hx hs hK ha henv'
  rw [he] at hb
  have ht := kernelPotential_reveal_sum K hKs z x (fun i => a.coeff (x i) * ξ i) m hupdate
  rw [hstart] at ht
  have hlin :
      2 * (∑ i ∈ Finset.range m, (a.coeff (x i) * (K * z i).coeff (x i)) * q i) -
          2 * r * (∑ i ∈ Finset.range m, a.coeff (x i) * (K * z i).coeff (x i)) ≤
        2 * (∑ i ∈ Finset.range m, (a.coeff (x i) * ξ i) * (K * z i).coeff (x i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hb0 := revealCoefficient_nonneg K a (z i) (x i) hK ha (hz i hi')
    have hc := mul_le_mul_of_nonneg_left (hq i hi') (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb0)
    nlinarith only [hc]
  apply upper_cutoff_drift_loss (kernelEnergy a)
    (∑ i ∈ Finset.range m, (a.coeff (x i) * ξ i) ^ 2)
    (∑ i ∈ Finset.range m, a.coeff (x i) * (K * z i).coeff (x i))
    (K.coeff 0) r (kernelMass K) ε
    (2 * (∑ i ∈ Finset.range m, (a.coeff (x i) * (K * z i).coeff (x i)) * q i))
    (kernelPotential K (z m) - kernelPotential K a)
  · exact kernelEnergy_nonneg a
  · exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  · exact hr
  · exact kernelMass_nonneg K hK
  · exact hb
  · exact hε
  · linarith only [ht, hlin]


theorem kernelEnergy_eq_enumerated_sum [DecidableEq G] (a : FiniteKernel G) (m : ℕ)
    (x : ℕ → G) (hx : Set.InjOn x (Finset.range m : Set ℕ))
    (hs : a.coeff.support ⊆ (Finset.range m).image x) :
    kernelEnergy a = ∑ i ∈ Finset.range m, a.coeff (x i) ^ 2 := by
  classical
  rw [kernelEnergy_eq_sum_of_support_subset a _ hs, Finset.sum_image hx]

theorem revealCoefficient_square_sum_le [DecidableEq G]
    (K a : FiniteKernel G) (m : ℕ) (x : ℕ → G) (z : ℕ → FiniteKernel G) (M : ℝ)
    (hx : Set.InjOn x (Finset.range m : Set ℕ))
    (hs : a.coeff.support ⊆ (Finset.range m).image x)
    (hK : ∀ y, 0 ≤ K.coeff y) (ha : ∀ y, 0 ≤ a.coeff y)
    (hz : ∀ i < m, ∀ y, 0 ≤ (z i).coeff y)
    (hM : ∀ i < m, ∀ y, (z i).coeff y ≤ M) :
    (∑ i ∈ Finset.range m, (a.coeff (x i) * (K * z i).coeff (x i)) ^ 2) ≤
      kernelMass K ^ 2 * M ^ 2 * kernelEnergy a := by
  classical
  have heq := kernelEnergy_eq_enumerated_sum a m x hx hs
  calc
    _ ≤ ∑ i ∈ Finset.range m, (kernelMass K ^ 2 * M ^ 2) * a.coeff (x i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hconv : (K * z i).coeff (x i) ≤ M * kernelMass K := by
        rw [mul_comm K (z i)]
        exact finiteKernel_mul_le_mass (z i) K M (hM i hi') hK (x i)
      have hb := mul_le_mul_of_nonneg_left hconv (ha (x i))
      have hb0 := revealCoefficient_nonneg K a (z i) (x i) hK ha (hz i hi')
      have hb' := pow_le_pow_left₀ hb0 hb 2
      convert hb' using 1
      ring
    _ = _ := by rw [← Finset.mul_sum, ← heq]

theorem coefficient_fourth_sum_le [DecidableEq G]
    (a : FiniteKernel G) (m : ℕ) (x : ℕ → G) (M : ℝ)
    (hx : Set.InjOn x (Finset.range m : Set ℕ))
    (hs : a.coeff.support ⊆ (Finset.range m).image x)
    (ha : ∀ y, 0 ≤ a.coeff y) (hM : ∀ y, a.coeff y ≤ M) :
    (∑ i ∈ Finset.range m, a.coeff (x i) ^ 4) ≤ M ^ 2 * kernelEnergy a := by
  classical
  have heq := kernelEnergy_eq_enumerated_sum a m x hx hs
  calc
    _ ≤ ∑ i ∈ Finset.range m, M ^ 2 * a.coeff (x i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hsq := pow_le_pow_left₀ (ha (x i)) (hM (x i)) 2
      have h := mul_le_mul_of_nonneg_right hsq (sq_nonneg (a.coeff (x i)))
      convert h using 1
      ring
    _ = _ := by rw [← Finset.mul_sum, ← heq]


end
end LeanPractice.PathOverlap.Internal
