module

public import LeanPractice.PathOverlap.Internal.PolymerRevealIncrements
public import LeanPractice.PathOverlap.Internal.IIDMeasurableVersions
public import Mathlib.Probability.Martingale.Basic
import LeanPractice.PathOverlap.Internal.FinitePhaseCutoffs
import Mathlib.Tactic

/-! The actual finite partial-total martingale uses only first moments of the weights. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace LeanPractice.PathOverlap.Internal
public section
variable {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)

theorem martingale_polymerRevealTotal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j))
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ) :
    Martingale (fun r z => polymerRevealTotal hd ν β hExp (fun j => ω j z) N r)
      (revealFiltration ω hMeas (latticeBox d (N + 1)) (latticeBox_nonempty d (N + 1)) N) P := by
  let s := latticeBox d (N + 1)
  let hs := latticeBox_nonempty d (N + 1)
  let m : ℕ+ := ⟨s.card, Finset.card_pos.mpr hs⟩
  let f := fun r z => polymerRevealTotal hd ν β hExp (fun j => ω j z) N r
  let ℱ := revealFiltration ω hMeas s hs N
  have hadp : StronglyAdapted ℱ f := fun r =>
    (measurable_polymerRevealTotal hd ν β hExp ω hMeas N r).stronglyMeasurable
  have hint (r : ℕ) : Integrable (f r) P :=
    integrable_polymerRevealTotal hd ν β hExp P ω hMeas hi hLaw N r
  apply martingale_of_condExp_sub_eq_zero_nat hadp hint
  intro r
  by_cases hr : r < N * s.card
  · let n := revealRow m r
    let x := cyclicSite s hs (r % s.card)
    let a := fun z => (polymerRowAverage hd ν β hExp (fun j => ω j z) n).coeff x
    let φ := fun y => normalizedDisorderWeight ν β hExp y - 1
    let g := fun z => a z * φ (ω (n, x) z)
    have hstep : f (r + 1) - f r = g := by
      funext z
      change polymerRevealTotal hd ν β hExp (fun j => ω j z) N (r + 1) -
        polymerRevealTotal hd ν β hExp (fun j => ω j z) N r = _
      exact polymerRevealTotal_step hd ν β hExp (fun j => ω j z) N r hr
    have hprod : Integrable g P := by
      rw [← hstep]
      exact (hint (r + 1)).sub (hint r)
    have ha : StronglyMeasurable[coordinateSigma ω (revealObserved s hs r)] a :=
      (measurable_polymerRowAverage_before_reveal hd ν β hExp ω s hs r x).stronglyMeasurable
    have hce := coordinate_centered_mul_condExp P ω hMeas hi ν (revealObserved s hs r)
      (revealObserved_next_notMem s hs r) (hLaw (n, x)) φ
      (measurable_normalizedWeightDefect ν β hExp) (integrable_normalizedWeightDefect ν β hExp)
      (integral_normalizedWeightDefect ν β hExp) a ha hprod
    rw [hstep]
    change P[g | coordinateSigma ω (revealObserved s hs (min r (N * s.card)))] =ᵐ[P] 0
    rw [Nat.min_eq_left hr.le]
    exact hce
  · have hr' : N * s.card ≤ r := Nat.le_of_not_gt hr
    have hc : f (r + 1) = f r := by
      funext z
      exact (polymerRevealTotal_of_le hd ν β hExp (fun j => ω j z) N (r + 1)
        (hr'.trans (Nat.le_succ r))).trans
          (polymerRevealTotal_of_le hd ν β hExp (fun j => ω j z) N r hr').symm
    simpa only [hc, sub_self, condExp_zero] using
      (Filter.EventuallyEq.rfl : (0 : Ω → ℝ) =ᵐ[P] 0)

theorem exists_polymerReveal_martingale_versions {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ) :
    ∃ (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ j, Measurable (X j)),
      iIndepFun X P ∧ (∀ j, IdentDistrib (X j) id P ν) ∧
      (∀ᵐ z ∂P, (fun j => ω j z) = (fun j => X j z)) ∧
      Martingale (fun r z => polymerRevealTotal hd ν β hExp (fun j => X j z) N r)
        (revealFiltration X hm (latticeBox d (N + 1)) (latticeBox_nonempty d (N + 1)) N) P := by
  obtain ⟨X, hm, hXi, hXL, he⟩ := exists_measurable_iid_versions P ν ω hi hLaw
  exact ⟨X, hm, hXi, hXL, he, martingale_polymerRevealTotal hd ν β hExp P X hm hXi hXL N⟩

end
end LeanPractice.PathOverlap.Internal
