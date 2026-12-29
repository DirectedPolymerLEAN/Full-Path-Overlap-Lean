module

public import LeanPractice.PathOverlap.AuxiliaryFiniteVolumeDefinitions
public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import LeanPractice.PathOverlap.Internal.FinitePartition
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import LeanPractice.PathOverlap.Internal.AuxiliaryPointwiseFreeEnergyLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap.Internal
public section

public theorem exists_unique_auxiliary_free_energy_limit : (
∀ {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (_hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (β : AdmissibleTemperature ν),
    let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
    let hν : Integrable id ν := Internal.integrable_disorder_id hexp
    let H (N : ℕ+) (t : ℝ) (z : Ω) : ℝ :=
      Real.log (auxiliaryPartitionFunction hd b (fun j => ω j z) N.val t) /
        (N.val : ℝ)
    let fN (N : ℕ+) (t : ℝ) : ℝ :=
      auxiliaryFiniteFreeEnergy hd ν P ω hν hLaw N b t
    ∃! f : ℝ → ℝ,
      (∀ t : ℝ,
        Tendsto (fun N : ℕ+ => fN N t) atTop (𝓝 (f t)) ∧
        (∀ᵐ z ∂P, Tendsto (fun N : ℕ+ => H N t z) atTop (𝓝 (f t))) ∧
        (∀ N : ℕ+, Integrable (fun z => |H N t z - f t|) P) ∧
        Tendsto (fun N : ℕ+ => ∫ z, |H N t z - f t| ∂P) atTop (𝓝 (0 : ℝ))) ∧
      ConvexOn ℝ Set.univ f ∧
      LipschitzWith 1 f ∧
      (∀ t : ℝ, f t - auxiliaryAnnealedFreeEnergy ν β t ≤ 0) ∧
      f 0 - auxiliaryAnnealedFreeEnergy ν β 0 =
        normalizedFreeEnergy hd ν hmean hsecond hexp β
) := by
  classical
  intro d hd ν _ hmean hsecond hexp Ω _ P _ ω hi hl β b hν H fN
  have hp (t : ℝ) : ∃! l : ℝ,
      Tendsto (fun N : ℕ+ => fN N t) atTop (𝓝 l) ∧
      (∀ᵐ z ∂P, Tendsto (fun N : ℕ+ => H N t z) atTop (𝓝 l)) ∧
      (∀ N : ℕ+, Integrable (fun z => |H N t z - l|) P) ∧
      Tendsto (fun N : ℕ+ => ∫ z, |H N t z - l| ∂P) atTop (𝓝 (0 : ℝ)) ∧
      l ≤ auxiliaryAnnealedFreeEnergy ν β t :=
    exists_unique_auxiliary_free_energy_limit_at hd ν hexp Ω P ω hi hl β t
  let f (t : ℝ) : ℝ := Classical.choose (hp t)
  have hf (t : ℝ) :
      Tendsto (fun N : ℕ+ => fN N t) atTop (𝓝 (f t)) ∧
      (∀ᵐ z ∂P, Tendsto (fun N : ℕ+ => H N t z) atTop (𝓝 (f t))) ∧
      (∀ N : ℕ+, Integrable (fun z => |H N t z - f t|) P) ∧
      Tendsto (fun N : ℕ+ => ∫ z, |H N t z - f t| ∂P) atTop (𝓝 (0 : ℝ)) ∧
      f t ≤ auxiliaryAnnealedFreeEnergy ν β t :=
    (Classical.choose_spec (hp t)).1
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a c ha hc hac
    simp only [smul_eq_mul]
    have hpoint (N : ℕ+) : fN N (a * x + c * y) ≤ a * fN N x + c * fN N y := by
      have h := (convexOn_auxiliaryFiniteFreeEnergy hd ν P ω hν hl N b).2 hx hy ha hc hac
      simpa only [smul_eq_mul] using h
    exact le_of_tendsto_of_tendsto (hf (a * x + c * y)).1
      (((hf x).1.const_mul a).add ((hf y).1.const_mul c))
      (Eventually.of_forall hpoint)
  have hLip : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    have htend := ((hf t).1.sub (hf s).1).abs
    have hpoint (N : ℕ+) : |fN N t - fN N s| ≤ |t - s| :=
      abs_auxiliaryFiniteFreeEnergy_sub_le hd ν P ω hν hl N b t s
    have h := le_of_tendsto htend (Eventually.of_forall hpoint)
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h
  have hzero : f 0 - auxiliaryAnnealedFreeEnergy ν β 0 =
      normalizedFreeEnergy hd ν hmean hsecond hexp β := by
    have hs := LeanPractice.PathOverlap.originalFreeEnergy_spec hd ν hmean hsecond hexp
      Ω P ω hi hl β
    have hNzero (N : ℕ+) : fN N 0 = originalFiniteFreeEnergy hd ν P ω hexp hi hl N β :=
      auxiliaryFiniteFreeEnergy_zero hd ν P ω hexp hi hl N β
    have hOld : Tendsto (fun N : ℕ+ => fN N 0) atTop
        (𝓝 (originalFreeEnergy hd ν hmean hsecond hexp β)) :=
      hs.1.congr' (Eventually.of_forall fun N => (hNzero N).symm)
    have heq : f 0 = originalFreeEnergy hd ν hmean hsecond hexp β :=
      tendsto_nhds_unique (hf 0).1 hOld
    rw [heq, auxiliaryAnnealedFreeEnergy_zero]
    rfl
  refine ⟨f, ⟨?_, hconv, hLip, ?_, hzero⟩, ?_⟩
  · intro t
    exact ⟨(hf t).1, (hf t).2.1, (hf t).2.2.1, (hf t).2.2.2.1⟩
  · intro t
    exact sub_nonpos.mpr (hf t).2.2.2.2
  · intro g hg
    funext t
    exact tendsto_nhds_unique (hg.1 t).1 (hf t).1

end
end LeanPractice.PathOverlap.Internal
