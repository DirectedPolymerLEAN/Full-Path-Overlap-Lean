module

public import LeanPractice.PathOverlap.Internal.TemperatureMonotonicity.MomentContinuity
public import LeanPractice.PathOverlap.Internal.LocalFreeEnergy
public import LeanPractice.PathOverlap.Frozen.FreeEnergyDerivative
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Finite-volume temperature order, including a finite upper moment endpoint. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem canonical_normalized_finite_coordinate_deriv_nonpos
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (d : ℕ) (hd : 0 < d) (N : ℕ+) (B : ℝ)
    (hB : Integrable (fun x : ℝ => Real.exp (B * x)) ν)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) B) :
    deriv (fun q : ℝ => canonicalFiniteCoordinate hd ν hexp N q - cgf id ν q) t ≤ 0 := by
  let a := t / 2
  let b := (t + B) / 2
  have ha : 0 < a := half_pos ht.1
  have hab : a < b := by dsimp [a, b]; linarith only [ht.1, ht.2]
  have hI : Icc a b ⊆ interior (integrableExpSet id ν) := by
    intro q hq
    apply Ioo_zero_subset_interior_integrableExpSet_of_endpoint ν B hB
    dsimp [a, b] at hq
    constructor <;> linarith only [hq.1, hq.2, ht.1, ht.2]
  have htab : t ∈ Icc a b := by
    dsimp [a, b]
    constructor <;> linarith only [ht.1, ht.2]
  obtain ⟨c, hc, hresponse⟩ := LeanPractice.PathOverlap.overlap_le_neg_free_energy_deriv
    ν hmean hsecond hexp a b ha hab hI
  let Ω := (ℕ+ × LatticeSite d) → ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let j : ℕ × LatticeSite d → ℕ+ × LatticeSite d :=
    fun p => (⟨p.1 + 1, Nat.succ_pos _⟩, p.2)
  have hj : Function.Injective j := by
    intro x y h
    apply Prod.ext
    · exact Nat.add_right_cancel (congrArg (fun p : ℕ+ × LatticeSite d => p.1.val) h)
    · exact congrArg (fun p : ℕ+ × LatticeSite d => p.2) h
  let X : (ℕ × LatticeSite d) → Ω → ℝ := fun p z => z (j p)
  have hi : iIndepFun X P := (canonical_disorder_iIndepFun d ν).precomp hj
  have hl : ∀ p, IdentDistrib (X p) id P ν := fun p => canonical_disorder_identDistrib d ν (j p)
  obtain ⟨s, hs, hbound⟩ := hresponse d hd Ω P X hi hl t htab N.val N.property
  change HasDerivAt (fun q : ℝ => canonicalFiniteCoordinate hd ν hexp N q - cgf id ν q) s t at hs
  have hnonneg : 0 ≤ c * (∫ z, fullPathOverlap hd ν
      ⟨t, lt_of_lt_of_le ha htab.1, interior_subset (hI htab)⟩
      (fun p => X p z) N.val N.property ∂P) := by
    apply mul_nonneg hc.le
    apply integral_nonneg
    intro z
    exact div_nonneg
      (Finset.sum_nonneg fun _k _ => Finset.sum_nonneg fun _x _ => sq_nonneg _)
      (Nat.cast_nonneg N.val)
  rw [hs.deriv]
  linarith only [hbound, hnonneg]

theorem canonical_normalized_finite_coordinate_antitoneOn
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (d : ℕ) (hd : 0 < d) (N : ℕ+) (a B : ℝ) (ha : 0 < a)
    (hB : Integrable (fun x : ℝ => Real.exp (B * x)) ν) :
    AntitoneOn (fun t : ℝ => canonicalFiniteCoordinate hd ν hexp N t - cgf id ν t)
      (Icc a B) := by
  have hsub : Icc a B ⊆ Icc (0 : ℝ) B := fun _ ht => ⟨ha.le.trans ht.1, ht.2⟩
  have hcont := (canonicalFiniteCoordinate_differentiable hd ν hexp N).continuous.continuousOn.sub
    ((continuousOn_cgf_zero_endpoint ν B hB).mono hsub)
  apply antitoneOn_of_deriv_nonpos (convex_Icc a B) hcont
  · intro t ht
    rw [interior_Icc] at ht
    have hInt : t ∈ interior (integrableExpSet id ν) :=
      Ioo_zero_subset_interior_integrableExpSet_of_endpoint ν B hB ⟨ha.trans ht.1, ht.2⟩
    exact ((canonicalFiniteCoordinate_differentiable hd ν hexp N t).sub
      (analyticAt_cgf hInt).differentiableAt).differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact canonical_normalized_finite_coordinate_deriv_nonpos ν hmean hsecond hexp d hd N B hB t
      ⟨ha.trans ht.1, ht.2⟩

end
end LeanPractice.PathOverlap.Internal
