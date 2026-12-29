module

public import LeanPractice.PathOverlap.Internal.FiniteRevealFiltration
public import LeanPractice.PathOverlap.Internal.PolymerRevealRows
import Mathlib.Tactic

/-! Predictability from the actual coefficient formula at a partial disorder reveal. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
namespace LeanPractice.PathOverlap.Internal
public section

theorem kernelMass_eq_sum_of_support_subset {G : Type*} [AddCommGroup G]
    (f : FiniteKernel G) (s : Finset G) (hs : f.coeff.support ⊆ s) :
    kernelMass f = ∑ x ∈ s, f.coeff x := by
  rw [kernelMass_eq_sum]
  exact Finsupp.sum_of_support_subset f.coeff hs _ (fun _ _ => rfl)

theorem measurable_fixedKernel_mul_coeff {G Ω : Type*} [AddCommGroup G]
    [MeasurableSpace Ω] (K : FiniteKernel G) (f : Ω → FiniteKernel G)
    (hm : ∀ x, Measurable (fun z => (f z).coeff x)) (x : G) :
    Measurable (fun z => (K * f z).coeff x) := by
  classical
  simp only [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  exact Finset.measurable_sum _ (fun y _ => (hm (-y + x)).const_mul (K.coeff y))

theorem measurable_kernelMass_of_support {G Ω : Type*} [AddCommGroup G]
    [MeasurableSpace Ω] (f : Ω → FiniteKernel G) (s : Finset G)
    (hs : ∀ z, (f z).coeff.support ⊆ s)
    (hm : ∀ x, Measurable (fun z => (f z).coeff x)) :
    Measurable (fun z => kernelMass (f z)) := by
  classical
  have heq : (fun z => kernelMass (f z)) = fun z => ∑ x ∈ s, (f z).coeff x :=
    funext fun z => kernelMass_eq_sum_of_support_subset (f z) s (hs z)
  rw [heq]
  exact Finset.measurable_sum s (fun x _ => hm x)

theorem measurable_polymerRowAverage_coeff_throughTime {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (n : ℕ+)
    (hm : ∀ j, j.1.val ≤ n.val - 1 → Measurable (ω j)) (x : LatticeSite d) :
    Measurable (fun z => (polymerRowAverage hd ν β hExp (fun j => ω j z) n).coeff x) := by
  exact measurable_fixedKernel_mul_coeff (simpleWalkKernel hd)
    (fun z => endpointPartitionKernel hd ν β hExp (fun j => ω j z) (n.val - 1))
    (measurable_endpointPartitionKernel_coeff_throughTime hd ν β hExp ω (n.val - 1) hm) x

theorem measurable_polymerRowAverage_before_reveal {Ω : Type*} {d : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (s : Finset (LatticeSite d)) (hs : s.Nonempty)
    (r : ℕ) (x : LatticeSite d) :
    @Measurable Ω ℝ (coordinateSigma ω (revealObserved s hs r)) inferInstance
      (fun z => (polymerRowAverage hd ν β hExp (fun j => ω j z)
        (revealRow ⟨s.card, Finset.card_pos.mpr hs⟩ r)).coeff x) := by
  let : MeasurableSpace Ω := coordinateSigma ω (revealObserved s hs r)
  apply measurable_polymerRowAverage_coeff_throughTime
  intro j hj
  apply measurable_coordinateSigma
  rw [mem_revealObserved]
  left
  change j.1.val ≤ r / s.card + 1 - 1 at hj
  simpa only [Nat.add_sub_cancel] using hj

theorem measurable_polymerRevealRow_before_reveal {Ω : Type*} {d : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (s : Finset (LatticeSite d)) (hs : s.Nonempty)
    (r : ℕ) (x : LatticeSite d) :
    @Measurable Ω ℝ (coordinateSigma ω (revealObserved s hs r)) inferInstance
      (fun z => (polymerRevealRow hd ν β hExp (fun j => ω j z) s
        (revealRow ⟨s.card, Finset.card_pos.mpr hs⟩ r) (r % s.card)).coeff x) := by
  let : MeasurableSpace Ω := coordinateSigma ω (revealObserved s hs r)
  let n := revealRow (⟨s.card, Finset.card_pos.mpr hs⟩ : ℕ+) r
  have ha := measurable_polymerRowAverage_before_reveal hd ν β hExp ω s hs r x
  by_cases hx : x ∈ sitePrefix s (r % s.card)
  · have hc : Measurable (ω (n, x)) := by
      apply measurable_coordinateSigma
      rw [mem_revealObserved]
      exact Or.inr ⟨rfl, hx⟩
    have hY : Measurable (fun z => normalizedDisorderWeight ν β hExp (ω (n, x) z)) := by
      exact ((hc.const_mul (β : ℝ)).sub_const (cgf id ν (β : ℝ))).exp
    simpa only [polymerRevealRow, kernelReveal_coeff, ite_eq_left hx, polymerRowFinal_coeff, n, Pi.mul_def]
      using ha.mul hY
  · simpa only [polymerRevealRow, kernelReveal_coeff, ite_eq_right hx] using ha

end
end LeanPractice.PathOverlap.Internal
