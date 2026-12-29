module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.ActualRenewalBounds
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.Uniform

/-! The generic short-span comparison applied to the actual proper renewal
kernel and its existing finite composition mass. Every premise is produced. -/
open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Providers
public section

theorem actual_uniform_short_span_comparison (ρ : ℝ) (hρ : 0 < ρ) :
    let K : ℕ → ℝ := threeDimensionalRenewalGap
    let u : ℕ → ℝ := fun n => DirectedPolymer.renewalMassFunction
      (fun _ g => threeDimensionalRenewalGap g.val) 0 n (Nat.zero_le _)
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∃ L0 : ℕ+, 4 ≤ L0.val ∧
      ∀ L : ℕ+, L0 ≤ L →
        (∀ s p q : ℕ, p ≤ s → s + L.val + 1 ≤ q →
          (∑ a ∈ Finset.Icc (s + 1) (s + L.val),
            ∑ b ∈ Finset.Icc a (s + L.val),
              if ((b - a : ℕ) : ℝ) ≤ ε * (L.val : ℝ) then
                K (a - p) * u (b - a) * K (q - b) else 0) ≤
            ρ * (∑ a ∈ Finset.Icc (s + 1) (s + L.val),
              ∑ b ∈ Finset.Icc a (s + L.val), K (a - p) * u (b - a) * K (q - b))) ∧
        (∀ s p : ℕ, p ≤ s →
          (∑ a ∈ Finset.Icc (s + 1) (s + L.val),
            if ((s + L.val - a : ℕ) : ℝ) ≤ ε * (L.val : ℝ) then
              K (a - p) * u (s + L.val - a) else 0) ≤
            ρ * (∑ a ∈ Finset.Icc (s + 1) (s + L.val), K (a - p) * u (s + L.val - a))) := by
  obtain ⟨cK, CK, cU, CU, hcK, hCK, hcU, hCU, h⟩ := actual_renewal_gap_and_cumulative_bounds
  exact FiniteComparison.exists_uniform_short_span_comparison
    threeDimensionalRenewalGap
    (fun n => DirectedPolymer.renewalMassFunction
      (fun _ g => threeDimensionalRenewalGap g.val) 0 n (Nat.zero_le _))
    cK CK cU CU hcK hCK hcU hCU (fun n => (h n).2.1)
    (fun n hn => ((h n).1 hn).1) (fun n hn => ((h n).1 hn).2)
    (fun n => (h n).2.2.1) (fun n => (h n).2.2.2) ρ hρ

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
