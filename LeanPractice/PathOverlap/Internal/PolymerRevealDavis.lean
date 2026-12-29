module

public import LeanPractice.PathOverlap.Internal.FiniteMartingaleDavis
public import LeanPractice.PathOverlap.Internal.PolymerRevealVariation
import Mathlib.Tactic

/-! The actual original-weight reveal martingale satisfies the exponent-one maximal bound. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace LeanPractice.PathOverlap.Internal
public section
variable {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)

theorem pathRunningAbsMaximum_polymerRevealTotal
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    pathRunningAbsMaximum (polymerRevealTotal hd ν β hExp ω N)
        (N * (latticeBox d (N + 1)).card) = polymerRevealMaximum hd ν β hExp ω N := by
  have he : (fun r => |polymerRevealTotal hd ν β hExp ω N r|) =
      polymerRevealTotal hd ν β hExp ω N :=
    funext fun r => abs_of_nonneg (polymerRevealTotal_nonneg hd ν β hExp ω N r)
  simp only [pathRunningAbsMaximum, polymerRevealMaximum, he]

theorem pathQuadraticVariation_polymerRevealTotal
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    pathQuadraticVariation (polymerRevealTotal hd ν β hExp ω N)
        (N * (latticeBox d (N + 1)).card) = 1 + polymerRevealVariation hd ν β hExp ω N := by
  simp only [pathQuadraticVariation, polymerRevealVariation, polymerRevealTotal_zero, one_pow]

theorem polymerReveal_davis {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ) :
    Integrable (fun z => Real.sqrt (1 + polymerRevealVariation hd ν β hExp (fun j => ω j z) N)) P ∧
      (∫ z, polymerRevealMaximum hd ν β hExp (fun j => ω j z) N ∂P) ≤
        24 * (∫ z, Real.sqrt (1 + polymerRevealVariation hd ν β hExp (fun j => ω j z) N) ∂P) := by
  obtain ⟨X, hm, hXi, hXL, he⟩ := exists_measurable_iid_versions P ν ω hi hLaw
  let f := fun r z => polymerRevealTotal hd ν β hExp (fun j => X j z) N r
  let ℱ := revealFiltration X hm (latticeBox d (N + 1)) (latticeBox_nonempty d (N + 1)) N
  let R := N * (latticeBox d (N + 1)).card
  have hM : Martingale f ℱ P := martingale_polymerRevealTotal hd ν β hExp P X hm hXi hXL N
  have hrootX : Integrable
      (fun z => Real.sqrt (1 + polymerRevealVariation hd ν β hExp (fun j => X j z) N)) P := by
    have h := integrable_sqrt_pathQuadraticVariation P ℱ f hM.stronglyAdapted hM.integrable R
    simpa only [f, R, pathQuadraticVariation_polymerRevealTotal] using h
  have hboundX : (∫ z, polymerRevealMaximum hd ν β hExp (fun j => X j z) N ∂P) ≤
      24 * (∫ z, Real.sqrt (1 + polymerRevealVariation hd ν β hExp (fun j => X j z) N) ∂P) := by
    have h := martingale_davis_nonnegative P ℱ f hM
      (fun z => polymerRevealTotal_zero hd ν β hExp (fun j => X j z) N)
      (fun r z => polymerRevealTotal_nonneg hd ν β hExp (fun j => X j z) N r) R
    simpa only [f, R, pathRunningAbsMaximum_polymerRevealTotal,
      pathQuadraticVariation_polymerRevealTotal] using h
  have hmAE : (fun z => polymerRevealMaximum hd ν β hExp (fun j => ω j z) N) =ᵐ[P]
      fun z => polymerRevealMaximum hd ν β hExp (fun j => X j z) N :=
    he.mono fun _ hz => congrArg (fun η => polymerRevealMaximum hd ν β hExp η N) hz
  have hvAE : (fun z => Real.sqrt (1 + polymerRevealVariation hd ν β hExp (fun j => ω j z) N)) =ᵐ[P]
      fun z => Real.sqrt (1 + polymerRevealVariation hd ν β hExp (fun j => X j z) N) :=
    he.mono fun _ hz => congrArg (fun η => Real.sqrt (1 + polymerRevealVariation hd ν β hExp η N)) hz
  refine ⟨hrootX.congr hvAE.symm, ?_⟩
  rw [integral_congr_ae hmAE, integral_congr_ae hvAE]
  exact hboundX

end
end LeanPractice.PathOverlap.Internal
