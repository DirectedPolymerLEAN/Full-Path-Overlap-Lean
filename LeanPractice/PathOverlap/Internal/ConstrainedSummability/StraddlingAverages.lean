module

public import LeanPractice.PathOverlap.WalkPinningRenewal
public import LeanPractice.PathOverlap.Internal.PathConcatenation

/-! Independence of literal finite prefix and suffix increment averages.
The unused middle increments are summed out; no independence of a transition
kernel depending on those middle increments is asserted or needed. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem average_walk_append_product (d M K : ℕ)
    (F : WalkSteps d M → ℝ) (G : WalkSteps d K → ℝ) :
    (∑ s : WalkSteps d (M + K),
      F (fun j => s (Fin.castAdd K j)) * G (fun j => s (Fin.natAdd M j))) /
        (2 * (d : ℝ)) ^ (M + K) =
      ((∑ a : WalkSteps d M, F a) / (2 * (d : ℝ)) ^ M) *
        ((∑ b : WalkSteps d K, G b) / (2 * (d : ℝ)) ^ K) := by
  let e : WalkSteps d M × WalkSteps d K ≃ WalkSteps d (M + K) := Fin.appendEquiv M K
  have hnum : (∑ s : WalkSteps d (M + K),
      F (fun j => s (Fin.castAdd K j)) * G (fun j => s (Fin.natAdd M j))) =
      (∑ a : WalkSteps d M, F a) * (∑ b : WalkSteps d K, G b) := by
    calc
      _ = ∑ p : WalkSteps d M × WalkSteps d K,
          F (fun j => (e p) (Fin.castAdd K j)) *
            G (fun j => (e p) (Fin.natAdd M j)) := (e.sum_comp _).symm
      _ = ∑ a : WalkSteps d M, ∑ b : WalkSteps d K, F a * G b := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        change F (fun j => (Fin.append a b) (Fin.castAdd K j)) *
          G (fun j => (Fin.append a b) (Fin.natAdd M j)) = _
        simp only [Fin.append_left, Fin.append_right]
      _ = _ := by
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
  rw [hnum, pow_add]
  exact (div_mul_div_comm _ _ _ _).symm

theorem average_walk_one {d : ℕ} (hd : 0 < d) (N : ℕ) :
    (∑ _s : WalkSteps d N, (1 : ℝ)) / (2 * (d : ℝ)) ^ N = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_walkSteps]
  exact div_self (pow_ne_zero _ (by positivity))

theorem average_walk_suffix {d : ℕ} (hd : 0 < d) (M K : ℕ)
    (G : WalkSteps d K → ℝ) :
    (∑ s : WalkSteps d (M + K), G (fun j => s (Fin.natAdd M j))) /
        (2 * (d : ℝ)) ^ (M + K) =
      (∑ b : WalkSteps d K, G b) / (2 * (d : ℝ)) ^ K := by
  simpa only [one_mul, average_walk_one hd] using
    average_walk_append_product d M K (fun _ => 1) G

theorem average_walk_three_blocks {d : ℕ} (hd : 0 < d) (i m j : ℕ)
    (F : WalkSteps d i → ℝ) (G : WalkSteps d j → ℝ) :
    (∑ s : WalkSteps d (i + (m + j)),
      F (fun k => s (Fin.castAdd (m + j) k)) *
        G (fun k => s (Fin.natAdd i (Fin.natAdd m k)))) /
          (2 * (d : ℝ)) ^ (i + (m + j)) =
      ((∑ a : WalkSteps d i, F a) / (2 * (d : ℝ)) ^ i) *
        ((∑ b : WalkSteps d j, G b) / (2 * (d : ℝ)) ^ j) := by
  have h := average_walk_append_product d i (m + j) F
    (fun t => G (fun k => t (Fin.natAdd m k)))
  rw [average_walk_suffix hd m j G] at h
  exact h

theorem average_walk_disjoint_flanks {d N : ℕ} (hd : 0 < d) (i j : ℕ)
    (hij : i + j ≤ N) (F : WalkSteps d i → ℝ) (G : WalkSteps d j → ℝ) :
    (∑ s : WalkSteps d N,
      F (fun k : Fin i => s ⟨k.val, by omega⟩) *
        G (fun k : Fin j => s ⟨(N - j) + k.val, by omega⟩)) /
          (2 * (d : ℝ)) ^ N =
      ((∑ a : WalkSteps d i, F a) / (2 * (d : ℝ)) ^ i) *
        ((∑ b : WalkSteps d j, G b) / (2 * (d : ℝ)) ^ j) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hij
  have hN : N = i + (m + j) := by omega
  clear hm
  subst N
  calc
    _ = (∑ s : WalkSteps d (i + (m + j)),
        F (fun k => s (Fin.castAdd (m + j) k)) *
          G (fun k => s (Fin.natAdd i (Fin.natAdd m k)))) /
            (2 * (d : ℝ)) ^ (i + (m + j)) := by
      apply congrArg (fun x : ℝ => x / (2 * (d : ℝ)) ^ (i + (m + j)))
      apply Finset.sum_congr rfl
      intro s _
      apply congrArg₂ (fun x y : ℝ => x * y)
      · apply congrArg F
        funext k
        rfl
      · apply congrArg G
        funext k
        apply congrArg s
        apply Fin.ext
        change ((i + (m + j)) - j) + k.val = i + (m + k.val)
        omega
    _ = _ := average_walk_three_blocks hd i m j F G

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
