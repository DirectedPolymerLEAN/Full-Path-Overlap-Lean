module

public import LeanPractice.PathOverlap.Internal.FiniteResponseCoordinates
import Drafts.PathOverlap.Frozen.NormalizedFreeEnergyDerivative
import LeanPractice.PathOverlap.Internal.QuantitativeTemperature.Secant

/-! Use the proved response estimate on the canonical environment. The
mean bound at the larger temperature is supplied at the call site. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal Topology

namespace LeanPractice.PathOverlap.Internal.QuantitativeTemperature
public section

theorem secant_of_finite_average (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x => Real.exp (a * |x|)) ν)
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hI : Icc a b ⊆ interior (integrableExpSet id ν)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (hd : 0 < d) (s t : AdmissibleTemperature ν),
    t.val ∈ Icc a b → s.val < t.val →
    let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
    let X (j : ℕ+ × LatticeSite d) (z : (ℕ+ × LatticeSite d) → ℝ) := z j
    let f := originalFreeEnergy hd ν hmean hsecond hexp
    ∀ C : ℝ, 0 ≤ C →
    (∀ N : ℕ+, -normalizedFiniteFreeEnergy hd ν Q X hexp
      (canonical_disorder_iIndepFun d ν) (canonical_disorder_identDistrib d ν) N t ≤
        (C / (N.val : ℝ)) * ∑ n : ↥(Finset.Icc (1 : ℕ) N.val),
          ∫ z, expectedIntervalOverlap (N := n.val) hd
            (⟨t.val, t.property.1.le⟩ : ℝ≥0) (fun j => X j z) 1 n.val
            (Nat.le_refl 1) (Finset.mem_Icc.mp n.property).1 (Nat.le_refl n.val) ∂Q) →
    -normalizedFreeEnergy hd ν hmean hsecond hexp t ≤
      (C / c) * (deriv (cgf id ν) t.val - (f t - f s) / (t.val - s.val)) := by
  obtain ⟨c, hc, hresponse⟩ :=
    LeanPractice.PathOverlap.expected_full_path_overlap_le_neg_normalized_free_energy_deriv.{0}
      ν hmean hsecond hexp a b ha hab hI
  refine ⟨c, hc, ?_⟩
  intro d hd s t ht hst Q X f C hC hgap
  have hi : iIndepFun X Q := canonical_disorder_iIndepFun d ν
  have hLaw (j : ℕ+ × LatticeSite d) : IdentDistrib (X j) id Q ν :=
    canonical_disorder_identDistrib d ν j
  let g := canonicalFiniteCoordinate hd ν hexp
  let R (n : ℕ+) : ℝ := ∫ z, expectedIntervalOverlap (N := n.val) hd
    (⟨t.val, t.property.1.le⟩ : ℝ≥0) (fun j => X j z) 1 n.val
    (Nat.le_refl 1) (Nat.succ_le_of_lt n.property) (Nat.le_refl n.val) ∂Q
  refine limit_gap_at_pair g R s.val t.val (f s) (f t) (cgf id ν t.val)
    (deriv (cgf id ν) t.val) C c hst hc hC
    (canonicalFiniteCoordinate_convex hd ν hexp)
    (fun N => canonicalFiniteCoordinate_differentiable hd ν hexp N t.val)
    (canonicalFiniteCoordinate_tendsto hd ν hmean hsecond hexp s)
    (canonicalFiniteCoordinate_tendsto hd ν hmean hsecond hexp t) ?_ ?_
  · intro n
    obtain ⟨m, hm, hr⟩ :=
      hresponse d hd ((ℕ+ × LatticeSite d) → ℝ) Q X hi hLaw t.val ht n
    have heq := normalizedFiniteFreeEnergy_slope_eq hd ν hexp Q X hi hLaw n t (hI ht) m hm
    change c * R n ≤ -m at hr
    rw [heq, neg_sub] at hr
    exact hr
  · intro N
    have hn := hgap N
    rw [normalizedFiniteFreeEnergy, ← canonicalFiniteCoordinate_eq hd ν hexp Q X hi hLaw N t] at hn
    exact hn

end
end LeanPractice.PathOverlap.Internal.QuantitativeTemperature
