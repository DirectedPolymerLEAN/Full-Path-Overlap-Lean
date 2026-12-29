module

public import LeanPractice.PathOverlap.Internal.RevealRowSums
public import LeanPractice.PathOverlap.Internal.RevealNoise
public import LeanPractice.PathOverlap.Internal.BoundedPolymerNoises
public import LeanPractice.PathOverlap.Internal.PolymerErrorCoefficients
public import LeanPractice.PathOverlap.Internal.PolymerRevealVariation
import Mathlib.Tactic

/-! The source errors, average energy and realized squares over physical times 1 through N. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LeanPractice.PathOverlap.Internal
public section
variable {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)

@[expose] noncomputable def polymerAccumulatedAverageEnergy
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) : ℝ :=
  ∑ n ∈ Finset.Icc (1 : ℕ+) N, kernelEnergy (polymerRowAverage hd ν β hExp ω n)

@[expose] noncomputable def polymerLinearError
    (ω : ℕ+ × LatticeSite d → ℝ) (N n₀ : ℕ+) (H : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc (1 : ℕ+) N, polymerRowLinearError hd ν β hExp ω
    (latticeBox d (N.val + 1)) (latticeBox_nonempty d (N.val + 1)) n n₀ H

@[expose] noncomputable def polymerSquareError
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) (K : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc (1 : ℕ+) N, polymerRowSquareError hd ν β hExp ω
    (latticeBox d (N.val + 1)) (latticeBox_nonempty d (N.val + 1)) n K

theorem polymerAccumulatedAverageEnergy_nonneg
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) :
    0 ≤ polymerAccumulatedAverageEnergy hd ν β hExp ω N :=
  Finset.sum_nonneg (fun _ _ => kernelEnergy_nonneg _)

theorem sum_polymerSquareErrorCoefficient {Ω : Type*}
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (N : ℕ+) (z : Ω) :
    let s := latticeBox d (N.val + 1)
    let hs := latticeBox_nonempty d (N.val + 1)
    (∑ r ∈ Finset.range (N.val * s.card), polymerSquareErrorCoefficient hd ν β hExp ω s hs r z) =
      polymerAccumulatedAverageEnergy hd ν β hExp (fun j => ω j z) N := by
  intro s hs
  let m : ℕ+ := ⟨s.card, Finset.card_pos.mpr hs⟩
  let f := fun (n : ℕ+) i =>
    (polymerRowAverage hd ν β hExp (fun j => ω j z) n).coeff (cyclicSite s hs i) ^ 2
  change (∑ r ∈ Finset.range (N.val * m.val), f (revealRow m r) (r % m.val)) = _
  rw [sum_reveal_rows m N f]
  apply Finset.sum_congr rfl
  intro n hn
  have hnN : n.val ≤ N.val := (Finset.mem_Icc.mp hn).2
  have hn' : n.val ≤ N.val + 1 := hnN.trans (Nat.le_succ N.val)
  have hcover : (polymerRowAverage hd ν β hExp (fun j => ω j z) n).coeff.support ⊆
      (Finset.range s.card).image (cyclicSite s hs) := by
    rw [cyclicSite_image_range]
    exact polymerRowAverage_support_box hd ν β hExp _ n (N.val + 1) hn'
  exact (kernelEnergy_eq_enumerated_sum _ s.card (cyclicSite s hs)
    (cyclicSite_injOn_range s hs) hcover).symm

theorem finiteNoiseSum_polymerLinearError {Ω : Type*}
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (N n₀ : ℕ+) (H : ℕ) (z : Ω) :
    let s := latticeBox d (N.val + 1)
    let hs := latticeBox_nonempty d (N.val + 1)
    let φ := centeredUpperTruncation ν (fun y => normalizedDisorderWeight ν β hExp y - 1) H
    finiteNoiseSum (polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀)
      (revealNoise ω s hs φ) (N.val * s.card) z =
        polymerLinearError hd ν β hExp (fun j => ω j z) N n₀ H := by
  intro s hs φ
  let m : ℕ+ := ⟨s.card, Finset.card_pos.mpr hs⟩
  let f := fun (n : ℕ+) i =>
    (2 * (polymerRowAverage hd ν β hExp (fun j => ω j z) n).coeff (cyclicSite s hs i) *
      (finiteWalkGreenKernel hd n₀.val * polymerRevealRow hd ν β hExp (fun j => ω j z) s n i).coeff (cyclicSite s hs i)) *
      φ (ω (n, cyclicSite s hs i) z)
  change (∑ r ∈ Finset.range (N.val * m.val), f (revealRow m r) (r % m.val)) = _
  rw [sum_reveal_rows m N f]
  apply Finset.sum_congr rfl
  intro n _
  change (∑ i ∈ Finset.range s.card, f n i) = 2 * ∑ i ∈ Finset.range s.card,
    ((polymerRowAverage hd ν β hExp (fun j => ω j z) n).coeff (cyclicSite s hs i) *
      (finiteWalkGreenKernel hd n₀.val * polymerRevealRow hd ν β hExp (fun j => ω j z) s n i).coeff (cyclicSite s hs i)) *
        φ (ω (n, cyclicSite s hs i) z)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by dsimp only [f]; ring)

theorem finiteNoiseSum_polymerSquareError {Ω : Type*}
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (N : ℕ+) (K : ℕ) (z : Ω) :
    let s := latticeBox d (N.val + 1)
    let hs := latticeBox_nonempty d (N.val + 1)
    let ξ := fun y => normalizedDisorderWeight ν β hExp y - 1
    let φ := fun y => truncatedSquare ξ K y - ∫ t, truncatedSquare ξ K t ∂ν
    finiteNoiseSum (polymerSquareErrorCoefficient hd ν β hExp ω s hs)
      (revealNoise ω s hs φ) (N.val * s.card) z =
        polymerSquareError hd ν β hExp (fun j => ω j z) N K := by
  intro s hs ξ φ
  let m : ℕ+ := ⟨s.card, Finset.card_pos.mpr hs⟩
  let f := fun (n : ℕ+) i =>
    (polymerRowAverage hd ν β hExp (fun j => ω j z) n).coeff (cyclicSite s hs i) ^ 2 *
      φ (ω (n, cyclicSite s hs i) z)
  change (∑ r ∈ Finset.range (N.val * m.val), f (revealRow m r) (r % m.val)) = _
  exact sum_reveal_rows m N f

theorem polymerRevealVariation_eq_row_sum
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) :
    polymerRevealVariation hd ν β hExp ω N.val =
      ∑ n ∈ Finset.Icc (1 : ℕ+) N, polymerRowSquareSum hd ν β hExp ω
        (latticeBox d (N.val + 1)) (latticeBox_nonempty d (N.val + 1)) n := by
  let s := latticeBox d (N.val + 1)
  let hs := latticeBox_nonempty d (N.val + 1)
  let m : ℕ+ := ⟨s.card, Finset.card_pos.mpr hs⟩
  let f := fun (n : ℕ+) i =>
    ((polymerRowAverage hd ν β hExp ω n).coeff (cyclicSite s hs i) *
      (normalizedDisorderWeight ν β hExp (ω (n, cyclicSite s hs i)) - 1)) ^ 2
  calc
    _ = ∑ r ∈ Finset.range (N.val * m.val), f (revealRow m r) (r % m.val) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [polymerRevealTotal_step hd ν β hExp ω N.val r (Finset.mem_range.mp hr)]
      rfl
    _ = _ := sum_reveal_rows m N f


theorem sum_physical_time_differences (N : ℕ+) (F : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc (1 : ℕ+) N, (F n.val - F (n.val - 1))) = F N.val - F 0 := by
  have h := sum_reveal_rows (1 : ℕ+) N (fun n _ => F n.val - F (n.val - 1))
  calc
    _ = ∑ r ∈ Finset.range N.val, (F (r + 1) - F r) := by
      simpa [revealRow] using h.symm
    _ = _ := Finset.sum_range_sub F N.val

theorem polymerAccumulatedAverageEnergy_le_pointMax
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) :
    polymerAccumulatedAverageEnergy hd ν β hExp ω N ≤
      ((N.val * (latticeBox d (N.val + 1)).card : ℕ) : ℝ) *
        normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N.val ^ 2 := by
  let s := latticeBox d (N.val + 1)
  let hs := latticeBox_nonempty d (N.val + 1)
  let ω' := fun j (_ : Unit) => ω j
  rw [← sum_polymerSquareErrorCoefficient hd ν β hExp ω' N ()]
  calc
    _ ≤ ∑ _r ∈ Finset.range (N.val * s.card),
        normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N.val ^ 2 := by
      apply Finset.sum_le_sum
      intro r hr
      exact polymerSquareErrorCoefficient_le hd ν β hExp ω' s hs N.val r
        (Finset.mem_range.mp hr) ()
    _ = _ := by simp only [s, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem polymer_truncated_square
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) (K : ℕ) :
    (∫ y, truncatedSquare (fun t => normalizedDisorderWeight ν β hExp t - 1) K y ∂ν) *
      polymerAccumulatedAverageEnergy hd ν β hExp ω N ≤
        polymerRevealVariation hd ν β hExp ω N.val - polymerSquareError hd ν β hExp ω N K := by
  have h := Finset.sum_le_sum (fun n (hn : n ∈ Finset.Icc (1 : ℕ+) N) =>
    polymerRow_truncated_square hd ν β hExp ω n (N.val + 1) K
      (show n.val ≤ N.val + 1 from (show n.val ≤ N.val from (Finset.mem_Icc.mp hn).2).trans (Nat.le_succ N.val)))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← polymerRevealVariation_eq_row_sum] at h
  exact h

theorem polymer_green_drift
    (ω : ℕ+ × LatticeSite d → ℝ) (N n₀ : ℕ+) (H : ℕ) (ε : ℝ)
    (hε : 8 * (n₀ : ℝ) * upperTailMean ν (fun y => normalizedDisorderWeight ν β hExp y - 1) H ≤ ε) :
    (finiteCollisionGreen hd n₀ - ε) * polymerRevealVariation hd ν β hExp ω N.val -
      (1 + ε) * polymerAccumulatedAverageEnergy hd ν β hExp ω N +
      polymerLinearError hd ν β hExp ω N n₀ H ≤
        kernelPotential (finiteWalkGreenKernel hd n₀.val) (endpointPartitionKernel hd ν β hExp ω N.val) -
          kernelPotential (finiteWalkGreenKernel hd n₀.val) (endpointPartitionKernel hd ν β hExp ω 0) := by
  have h := Finset.sum_le_sum (fun n (hn : n ∈ Finset.Icc (1 : ℕ+) N) =>
    polymerRow_green_drift hd ν β hExp ω n n₀ (N.val + 1) H
      (show n.val ≤ N.val + 1 from (show n.val ≤ N.val from (Finset.mem_Icc.mp hn).2).trans (Nat.le_succ N.val)) ε hε)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← polymerRevealVariation_eq_row_sum] at h
  rw [sum_physical_time_differences N (fun k =>
    kernelPotential (finiteWalkGreenKernel hd n₀.val) (endpointPartitionKernel hd ν β hExp ω k))] at h
  exact h


theorem finiteNoiseVariance_polymerLinear_le {Ω : Type*}
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (N n₀ : ℕ+) (v : ℝ≥0) (z : Ω) :
    let s := latticeBox d (N.val + 1)
    let hs := latticeBox_nonempty d (N.val + 1)
    finiteNoiseVariance v (polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀) (N.val * s.card) z ≤
      (4 * (n₀ : ℝ) ^ 2 * v) *
        normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N.val ^ 2 *
          polymerAccumulatedAverageEnergy hd ν β hExp (fun j => ω j z) N := by
  intro s hs
  let M := normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N.val
  calc
    _ ≤ ∑ r ∈ Finset.range (N.val * s.card),
        (v : ℝ) * (4 * (n₀ : ℝ) ^ 2 * M ^ 2 * polymerSquareErrorCoefficient hd ν β hExp ω s hs r z) := by
      apply Finset.sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_left
        (polymerLinearErrorCoefficient_square_le hd ν β hExp ω s hs n₀ N.val r
          (Finset.mem_range.mp hr) z) v.property
    _ = (4 * (n₀ : ℝ) ^ 2 * v) * M ^ 2 *
        (∑ r ∈ Finset.range (N.val * s.card), polymerSquareErrorCoefficient hd ν β hExp ω s hs r z) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [sum_polymerSquareErrorCoefficient]

theorem finiteNoiseVariance_polymerSquare_le {Ω : Type*}
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (N : ℕ+) (v : ℝ≥0) (z : Ω) :
    let s := latticeBox d (N.val + 1)
    let hs := latticeBox_nonempty d (N.val + 1)
    finiteNoiseVariance v (polymerSquareErrorCoefficient hd ν β hExp ω s hs) (N.val * s.card) z ≤
      (v : ℝ) * normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N.val ^ 2 *
        polymerAccumulatedAverageEnergy hd ν β hExp (fun j => ω j z) N := by
  intro s hs
  let M := normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N.val
  calc
    _ ≤ ∑ r ∈ Finset.range (N.val * s.card),
        (v : ℝ) * (M ^ 2 * polymerSquareErrorCoefficient hd ν β hExp ω s hs r z) := by
      apply Finset.sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_left
        (polymerSquareErrorCoefficient_square_le hd ν β hExp ω s hs N.val r
          (Finset.mem_range.mp hr) z) v.property
    _ = (v : ℝ) * M ^ 2 *
        (∑ r ∈ Finset.range (N.val * s.card), polymerSquareErrorCoefficient hd ν β hExp ω s hs r z) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [sum_polymerSquareErrorCoefficient]


theorem polymer_errors_lintegral_le_variances {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ j, Measurable (ω j)) (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N n₀ : ℕ+) (K H : ℕ) :
    let ξ := fun y => normalizedDisorderWeight ν β hExp y - 1
    let ζ := centeredUpperTruncation ν ξ H
    let ψ := fun y => truncatedSquare ξ K y - ∫ t, truncatedSquare ξ K t ∂ν
    let vζ : ℝ≥0 := ⟨∫ y, ζ y ^ 2 ∂ν, integral_nonneg (fun y => sq_nonneg (ζ y))⟩
    let vψ : ℝ≥0 := ⟨∫ y, ψ y ^ 2 ∂ν, integral_nonneg (fun y => sq_nonneg (ψ y))⟩
    let s := latticeBox d (N.val + 1)
    let hs := latticeBox_nonempty d (N.val + 1)
    ((∫⁻ z, ENNReal.ofReal (Real.sqrt |polymerLinearError hd ν β hExp (fun j => ω j z) N n₀ H|) ∂P) ≤
      3 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt
        (finiteNoiseVariance vζ (polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀) (N.val * s.card) z))) ∂P)) ∧
    ((∫⁻ z, ENNReal.ofReal (Real.sqrt |polymerSquareError hd ν β hExp (fun j => ω j z) N K|) ∂P) ≤
      3 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt
        (finiteNoiseVariance vψ (polymerSquareErrorCoefficient hd ν β hExp ω s hs) (N.val * s.card) z))) ∂P)) := by
  intro ξ ζ ψ vζ vψ s hs
  obtain ⟨Hζ, Hψ, hmζ, hmψ, hbζ, hbψ, hζ0, hψ0, _, _⟩ :=
    bounded_centered_polymer_noise_inputs ν β hExp K H
  constructor
  · have h := revealNoise_terminal_moment P ω hMeas hIndep ν hLaw s hs N.val ζ hmζ Hζ hbζ hζ0
      (polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀)
      (fun r hr => stronglyMeasurable_polymerLinearErrorCoefficient hd ν β hExp ω hMeas s hs n₀ N.val r hr)
    have heq : finiteNoiseSum (polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀)
        (revealNoise ω s hs ζ) (N.val * s.card) =
        fun z => polymerLinearError hd ν β hExp (fun j => ω j z) N n₀ H := by
      funext z
      exact finiteNoiseSum_polymerLinearError hd ν β hExp ω N n₀ H z
    rw [heq] at h
    exact h
  · have h := revealNoise_terminal_moment P ω hMeas hIndep ν hLaw s hs N.val ψ hmψ Hψ hbψ hψ0
      (polymerSquareErrorCoefficient hd ν β hExp ω s hs)
      (fun r hr => stronglyMeasurable_polymerSquareErrorCoefficient hd ν β hExp ω hMeas s hs N.val r hr)
    have heq : finiteNoiseSum (polymerSquareErrorCoefficient hd ν β hExp ω s hs)
        (revealNoise ω s hs ψ) (N.val * s.card) =
        fun z => polymerSquareError hd ν β hExp (fun j => ω j z) N K := by
      funext z
      exact finiteNoiseSum_polymerSquareError hd ν β hExp ω N K z
    rw [heq] at h
    exact h


theorem polymer_errors_lintegral_le_variances_of_iid {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N n₀ : ℕ+) (K H : ℕ) :
    let ξ := fun y => normalizedDisorderWeight ν β hExp y - 1
    let ζ := centeredUpperTruncation ν ξ H
    let ψ := fun y => truncatedSquare ξ K y - ∫ t, truncatedSquare ξ K t ∂ν
    let vζ : ℝ≥0 := ⟨∫ y, ζ y ^ 2 ∂ν, integral_nonneg (fun y => sq_nonneg (ζ y))⟩
    let vψ : ℝ≥0 := ⟨∫ y, ψ y ^ 2 ∂ν, integral_nonneg (fun y => sq_nonneg (ψ y))⟩
    let s := latticeBox d (N.val + 1)
    let hs := latticeBox_nonempty d (N.val + 1)
    ((∫⁻ z, ENNReal.ofReal (Real.sqrt |polymerLinearError hd ν β hExp (fun j => ω j z) N n₀ H|) ∂P) ≤
      3 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt
        (finiteNoiseVariance vζ (polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀) (N.val * s.card) z))) ∂P)) ∧
    ((∫⁻ z, ENNReal.ofReal (Real.sqrt |polymerSquareError hd ν β hExp (fun j => ω j z) N K|) ∂P) ≤
      3 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt
        (finiteNoiseVariance vψ (polymerSquareErrorCoefficient hd ν β hExp ω s hs) (N.val * s.card) z))) ∂P)) := by
  intro ξ ζ ψ vζ vψ s hs
  obtain ⟨X, hm, hXi, hXL, he⟩ := exists_measurable_iid_versions P ν ω hIndep hLaw
  have h := polymer_errors_lintegral_le_variances hd ν β hExp P X hm hXi hXL N n₀ K H
  have hL : (∫⁻ z, ENNReal.ofReal (Real.sqrt |polymerLinearError hd ν β hExp (fun j => ω j z) N n₀ H|) ∂P) =
      ∫⁻ z, ENNReal.ofReal (Real.sqrt |polymerLinearError hd ν β hExp (fun j => X j z) N n₀ H|) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
  have hU : (∫⁻ z, ENNReal.ofReal (Real.sqrt |polymerSquareError hd ν β hExp (fun j => ω j z) N K|) ∂P) =
      ∫⁻ z, ENNReal.ofReal (Real.sqrt |polymerSquareError hd ν β hExp (fun j => X j z) N K|) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
  have hBL : (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt
      (finiteNoiseVariance vζ (polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀) (N.val * s.card) z))) ∂P) =
      ∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt
      (finiteNoiseVariance vζ (polymerLinearErrorCoefficient hd ν β hExp X s hs n₀) (N.val * s.card) z))) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [he] with z hz
    have hb : finiteNoiseVariance vζ (polymerLinearErrorCoefficient hd ν β hExp ω s hs n₀) (N.val * s.card) z =
        finiteNoiseVariance vζ (polymerLinearErrorCoefficient hd ν β hExp X s hs n₀) (N.val * s.card) z := by
      apply Finset.sum_congr rfl
      intro r _
      dsimp only [polymerLinearErrorCoefficient]
      rw [hz]
    exact congrArg (fun b => ENNReal.ofReal (Real.sqrt (Real.sqrt b))) hb
  have hBU : (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt
      (finiteNoiseVariance vψ (polymerSquareErrorCoefficient hd ν β hExp ω s hs) (N.val * s.card) z))) ∂P) =
      ∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt
      (finiteNoiseVariance vψ (polymerSquareErrorCoefficient hd ν β hExp X s hs) (N.val * s.card) z))) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [he] with z hz
    have hb : finiteNoiseVariance vψ (polymerSquareErrorCoefficient hd ν β hExp ω s hs) (N.val * s.card) z =
        finiteNoiseVariance vψ (polymerSquareErrorCoefficient hd ν β hExp X s hs) (N.val * s.card) z := by
      apply Finset.sum_congr rfl
      intro r _
      dsimp only [polymerSquareErrorCoefficient]
      rw [hz]
    exact congrArg (fun b => ENNReal.ofReal (Real.sqrt (Real.sqrt b))) hb
  constructor
  · rw [hL, hBL]
    exact h.1
  · rw [hU, hBU]
    exact h.2

end
end LeanPractice.PathOverlap.Internal
