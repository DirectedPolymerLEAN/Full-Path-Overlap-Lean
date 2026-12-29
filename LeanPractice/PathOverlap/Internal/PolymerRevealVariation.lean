module

public import LeanPractice.PathOverlap.Internal.PolymerRevealMaximum
import Mathlib.Tactic

/-! The realized square sum is finite in square-root expectation, even for infinite variance. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LeanPractice.PathOverlap.Internal
public section
variable {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)

@[expose] noncomputable def polymerRevealVariation
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (N * (latticeBox d (N + 1)).card),
    (polymerRevealTotal hd ν β hExp ω N (r + 1) - polymerRevealTotal hd ν β hExp ω N r) ^ 2

theorem polymerRevealTotal_increment_abs_le_pointMax
    (ω : ℕ+ × LatticeSite d → ℝ) (N r : ℕ)
    (hr : r < N * (latticeBox d (N + 1)).card) :
    |polymerRevealTotal hd ν β hExp ω N (r + 1) - polymerRevealTotal hd ν β hExp ω N r| ≤
      normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N := by
  let s := latticeBox d (N + 1)
  let hs := latticeBox_nonempty d (N + 1)
  let n := revealRow (⟨s.card, Finset.card_pos.mpr hs⟩ : ℕ+) r
  let x := cyclicSite s hs (r % s.card)
  have hn : n.val ≤ N := revealRow_le_of_lt _ r N hr
  have hdelta : polymerRevealTotal hd ν β hExp ω N (r + 1) -
      polymerRevealTotal hd ν β hExp ω N r =
        (endpointPartitionKernel hd ν β hExp ω n.val).coeff x -
          (polymerRowAverage hd ν β hExp ω n).coeff x := by
    rw [polymerRevealTotal_step hd ν β hExp ω N r hr, polymerRowFinal_coeff]
    ring
  have ha0 := polymerRowAverage_nonneg hd ν β hExp ω n x
  have hw0 := endpointPartitionKernel_nonneg hd ν β hExp ω n.val x
  have hwM := endpointPartitionKernel_le_pointMax hd ν β hExp ω n.val N hn x
  have haM := averagedEndpointPartitionKernel_le_pointMax hd ν β hExp ω (n.val - 1) N
    ((Nat.sub_le n.val 1).trans hn) x
  change (polymerRowAverage hd ν β hExp ω n).coeff x ≤ _ at haM
  rw [hdelta]
  apply abs_le.mpr
  constructor <;> linarith only [ha0, hw0, haM, hwM]

theorem polymerRevealVariation_nonneg (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    0 ≤ polymerRevealVariation hd ν β hExp ω N :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem polymerRevealVariation_le_pointMax_sq (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    polymerRevealVariation hd ν β hExp ω N ≤
      (N * (latticeBox d (N + 1)).card : ℕ) *
        normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N ^ 2 := by
  let R := N * (latticeBox d (N + 1)).card
  let M := normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N
  have hM : 0 ≤ M := normalizedPointToPointPartitionFunctionMax_nonneg hd ν β hExp ω N
  calc
    _ ≤ ∑ _r ∈ Finset.range R, M ^ 2 := by
      apply Finset.sum_le_sum
      intro r hr
      have h := (sq_le_sq₀ (abs_nonneg _) hM).mpr
        (polymerRevealTotal_increment_abs_le_pointMax hd ν β hExp ω N r (Finset.mem_range.mp hr))
      simpa only [sq_abs] using h
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, R, M]

theorem sqrt_polymerRevealVariation_le (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    Real.sqrt (polymerRevealVariation hd ν β hExp ω N) ≤
      Real.sqrt (N * (latticeBox d (N + 1)).card : ℕ) *
        normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N := by
  have h := Real.sqrt_le_sqrt (polymerRevealVariation_le_pointMax_sq hd ν β hExp ω N)
  rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs,
    abs_of_nonneg (normalizedPointToPointPartitionFunctionMax_nonneg hd ν β hExp ω N)] at h

theorem measurable_polymerRevealVariation {Ω : Type*} [MeasurableSpace Ω]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j)) (N : ℕ) :
    Measurable (fun z => polymerRevealVariation hd ν β hExp (fun j => ω j z) N) := by
  have hm (r : ℕ) : Measurable (fun z => polymerRevealTotal hd ν β hExp (fun j => ω j z) N r) :=
    (measurable_polymerRevealTotal hd ν β hExp ω hMeas N r).mono (Filtration.le _ r) le_rfl
  exact Finset.measurable_sum _ (fun r _ => ((hm (r + 1)).sub (hm r)).pow_const 2)

theorem integrable_sqrt_polymerRevealVariation_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j))
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ) :
    Integrable (fun z => Real.sqrt (polymerRevealVariation hd ν β hExp (fun j => ω j z) N)) P := by
  have hiM := (integrable_normalizedPointToPointPartitionFunctionMax hd ν β hExp P ω hi hLaw N).const_mul
    (Real.sqrt (N * (latticeBox d (N + 1)).card : ℕ))
  apply hiM.mono'
    (measurable_polymerRevealVariation hd ν β hExp ω hMeas N).sqrt.stronglyMeasurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_polymerRevealVariation_le hd ν β hExp (fun j => ω j z) N

theorem integrable_sqrt_polymerRevealVariation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ) :
    Integrable (fun z => Real.sqrt (polymerRevealVariation hd ν β hExp (fun j => ω j z) N)) P := by
  obtain ⟨X, hm, hXi, hXL, he⟩ := exists_measurable_iid_versions P ν ω hi hLaw
  apply (integrable_sqrt_polymerRevealVariation_measurable hd ν β hExp P X hm hXi hXL N).congr
  exact he.mono fun z hz => congrArg (fun η => Real.sqrt (polymerRevealVariation hd ν β hExp η N)) hz.symm

end
end LeanPractice.PathOverlap.Internal
