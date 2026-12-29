module

public import LeanPractice.PathOverlap.Internal.FiniteRevealFiltration
public import LeanPractice.PathOverlap.Internal.TerminalNoiseMoment
import Mathlib.Tactic

/-! The actual next disorder coordinate supplies bounded centered reveal noises. -/
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
namespace LeanPractice.PathOverlap.Internal
public section

@[expose] noncomputable def revealNoise {G Ω : Type*} [DecidableEq G]
    (ω : (ℕ+ × G) → Ω → ℝ) (s : Finset G) (hs : s.Nonempty)
    (φ : ℝ → ℝ) (r : ℕ) (z : Ω) : ℝ :=
  φ (ω (revealRow ⟨s.card, Finset.card_pos.mpr hs⟩ r, cyclicSite s hs (r % s.card)) z)

theorem revealObserved_next_mem {G : Type*} [DecidableEq G]
    (s : Finset G) (hs : s.Nonempty) (r : ℕ) :
    (revealRow ⟨s.card, Finset.card_pos.mpr hs⟩ r,
      cyclicSite s hs (r % s.card)) ∈ revealObserved s hs (r + 1) := by
  let m : ℕ+ := ⟨s.card, Finset.card_pos.mpr hs⟩
  rw [mem_revealObserved]
  change r / m.val + 1 ≤ (r + 1) / m.val ∨
    (r / m.val + 1 = (r + 1) / m.val + 1 ∧
      cyclicSite s hs (r % s.card) ∈ sitePrefix s ((r + 1) % m.val))
  rw [reveal_div_succ m r, reveal_mod_succ m r]
  by_cases he : r % m.val + 1 = m.val
  · left
    simp only [he, ↓reduceIte, le_refl]
  · right
    constructor
    · simp only [he, ↓reduceIte, Nat.add_zero]
    · simp only [he, ↓reduceIte]
      change cyclicSite s hs (r % s.card) ∈ sitePrefix s (r % s.card + 1)
      rw [sitePrefix_succ_cyclicSite s hs (r % s.card) (Nat.mod_lt r (Finset.card_pos.mpr hs))]
      exact Finset.mem_insert_self _ _

theorem stronglyMeasurable_revealNoise_next {G Ω : Type*} [DecidableEq G] [MeasurableSpace Ω]
    (ω : (ℕ+ × G) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j))
    (s : Finset G) (hs : s.Nonempty) (N r : ℕ) (hr : r < N * s.card)
    (φ : ℝ → ℝ) (hφm : Measurable φ) :
    StronglyMeasurable[revealFiltration ω hMeas s hs N (r + 1)] (revealNoise ω s hs φ r) := by
  change StronglyMeasurable[coordinateSigma ω (revealObserved s hs (min (r + 1) (N * s.card)))] _
  rw [Nat.min_eq_left (Nat.succ_le_of_lt hr)]
  let : MeasurableSpace Ω := coordinateSigma ω (revealObserved s hs (r + 1))
  exact (hφm.comp (measurable_coordinateSigma ω _ (revealObserved_next_mem s hs r))).stronglyMeasurable

theorem revealNoise_condExp {G Ω : Type*} [DecidableEq G] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × G) → Ω → ℝ)
    (hMeas : ∀ j, Measurable (ω j)) (hIndep : iIndepFun ω P)
    (ν : Measure ℝ) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (s : Finset G) (hs : s.Nonempty) (N r : ℕ) (hr : r < N * s.card)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφi : Integrable φ ν) :
    Integrable (revealNoise ω s hs φ r) P ∧
      P[revealNoise ω s hs φ r | revealFiltration ω hMeas s hs N r] =ᵐ[P]
        fun _ => ∫ y, φ y ∂ν := by
  change Integrable _ P ∧
    P[_ | coordinateSigma ω (revealObserved s hs (min r (N * s.card)))] =ᵐ[P] _
  rw [Nat.min_eq_left hr.le]
  exact coordinate_noise_condExp P ω hMeas hIndep ν _
    (revealObserved_next_notMem s hs r) (hLaw _) φ hφm hφi

theorem revealNoise_terminal_moment {G Ω : Type*} [DecidableEq G] [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × G) → Ω → ℝ)
    (hMeas : ∀ j, Measurable (ω j)) (hIndep : iIndepFun ω P)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (s : Finset G) (hs : s.Nonempty) (N : ℕ)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (H : ℝ≥0) (hφb : ∀ y, |φ y| ≤ H)
    (hφ0 : ∫ y, φ y ∂ν = 0)
    (c : ℕ → Ω → ℝ)
    (hc : ∀ r < N * s.card, StronglyMeasurable[revealFiltration ω hMeas s hs N r] (c r)) :
    let v : ℝ≥0 := ⟨∫ y, φ y ^ 2 ∂ν, integral_nonneg (fun y => sq_nonneg (φ y))⟩
    (∫⁻ z, ENNReal.ofReal (Real.sqrt |finiteNoiseSum c (revealNoise ω s hs φ) (N * s.card) z|) ∂P) ≤
      3 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (finiteNoiseVariance v c (N * s.card) z))) ∂P) := by
  intro v
  have hφi : Integrable φ ν := by
    apply Integrable.of_bound hφm.stronglyMeasurable.aestronglyMeasurable (H : ℝ)
    exact Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hφb y
  have hφ2i := integrable_real_pow_of_bound ν φ hφm.stronglyMeasurable H hφb 2
  apply lintegral_sqrt_finiteNoiseSum_le P (revealFiltration ω hMeas s hs N) c
    (revealNoise ω s hs φ) (N * s.card) H v hc
  · intro r hr
    exact stronglyMeasurable_revealNoise_next ω hMeas s hs N r hr φ hφm
  · intro r _ z
    exact hφb _
  · intro r hr
    have h := (revealNoise_condExp P ω hMeas hIndep ν hLaw s hs N r hr φ hφm hφi).2
    filter_upwards [h] with z hz
    simpa only [hφ0, Pi.zero_apply] using hz
  · intro r hr
    exact (revealNoise_condExp P ω hMeas hIndep ν hLaw s hs N r hr
      (fun y => φ y ^ 2) (hφm.pow_const 2) hφ2i).2

end
end LeanPractice.PathOverlap.Internal
