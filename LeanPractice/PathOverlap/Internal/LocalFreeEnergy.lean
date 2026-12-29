module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import LeanPractice.PathOverlap.Internal.IidFreeEnergy
public import LeanPractice.PathOverlap.Internal.FiniteFreeEnergyConvexity
public import LeanPractice.PathOverlap.Internal.TemperatureInterval
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.LiminfLimsup

/-! Local convex analysis of the actual free energies. The finite real coordinate
is a finite exponential-sum expression. Its identification with a polymer free
energy is asserted only at positive admissible temperatures. The infinite
coordinate always evaluates the frozen free energy at a valid temperature. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
@[expose] public section

noncomputable def canonicalFiniteCoordinate {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (N : ℕ+) (t : ℝ) : ℝ :=
  rawFiniteFreeEnergy hd ν (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν))
    (fun j η => η ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2)) hexp
    (fun _ => canonical_disorder_identDistrib d ν _) N.val N.property t

theorem canonicalFiniteCoordinate_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (N : ℕ+) (β : AdmissibleTemperature ν) :
    canonicalFiniteCoordinate hd ν hexp N β.val =
      originalFiniteFreeEnergy hd ν P X hexp hi hLaw N β := by
  rw [originalFiniteFreeEnergy_eq_of_iid_law hd ν hexp P
    (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) X
    (fun j η => η j) hi (canonical_disorder_iIndepFun d ν) hLaw
    (canonical_disorder_identDistrib d ν), originalFiniteFreeEnergy_eq_pilot]
  rfl

theorem canonicalFiniteCoordinate_convex {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (N : ℕ+) : ConvexOn ℝ univ (canonicalFiniteCoordinate hd ν hexp N) := by
  unfold canonicalFiniteCoordinate
  apply convexOn_finiteFreeEnergyCoordinate
  intro j
  exact measurable_pi_apply _

theorem canonicalFiniteCoordinate_differentiable {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (N : ℕ+) : Differentiable ℝ (canonicalFiniteCoordinate hd ν hexp N) := by
  unfold canonicalFiniteCoordinate
  apply differentiable_finiteFreeEnergyCoordinate
  intro j
  exact measurable_pi_apply _

theorem canonicalFiniteCoordinate_tendsto {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) :
    Tendsto (fun N : ℕ+ => canonicalFiniteCoordinate hd ν hexp N β.val) atTop
      (𝓝 (originalFreeEnergy hd ν hmean hsecond hexp β)) := by
  have h := (originalFreeEnergy_spec hd ν hmean hsecond hexp
    ((ℕ+ × LatticeSite d) → ℝ)
    (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) (fun j η => η j)
    (canonical_disorder_iIndepFun d ν) (canonical_disorder_identDistrib d ν) β).1
  convert h using 1
  funext N
  exact canonicalFiniteCoordinate_eq hd ν hexp _ _
    (canonical_disorder_iIndepFun d ν) (canonical_disorder_identDistrib d ν) N β

theorem originalFreeEnergy_convexOn_interval {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (a b : ℝ) (hab : a ≤ b)
    (hI : Icc a b ⊆ {t : ℝ | 0 < t ∧ t ∈ integrableExpSet id ν}) :
    ConvexOn ℝ (Icc a b) (fun t => originalFreeEnergy hd ν hmean hsecond hexp
      (intervalTemperature a b hab hI t)) := by
  let g := fun t => originalFreeEnergy hd ν hmean hsecond hexp
    (intervalTemperature a b hab hI t)
  have hlim (x : ℝ) (hx : x ∈ Icc a b) :
      Tendsto (fun N : ℕ+ => canonicalFiniteCoordinate hd ν hexp N x) atTop (𝓝 (g x)) := by
    have h := canonicalFiniteCoordinate_tendsto hd ν hmean hsecond hexp
      (intervalTemperature a b hab hI x)
    rwa [intervalTemperature_val a b hab hI hx] at h
  refine ⟨convex_Icc a b, ?_⟩
  intro x hx y hy p q hp hq hpq
  have hz := (convex_Icc a b) hx hy hp hq hpq
  exact le_of_tendsto_of_tendsto (hlim _ hz)
    (((hlim x hx).const_mul p).add ((hlim y hy).const_mul q))
    (Eventually.of_forall fun N => (canonicalFiniteCoordinate_convex hd ν hexp N).2
      (mem_univ x) (mem_univ y) hp hq hpq)

end
end LeanPractice.PathOverlap.Internal
