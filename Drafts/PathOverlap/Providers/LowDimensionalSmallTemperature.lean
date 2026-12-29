module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies

import LeanPractice.PathOverlap.Internal.LowTemperature.DimensionOneFreeEnergy
import LeanPractice.PathOverlap.Internal.LowTemperature.BlockVisitComparison
import LeanPractice.PathOverlap.Internal.LowTemperature.BlockWalkIntegration
import LeanPractice.PathOverlap.Internal.LowTemperature.BlockParameters
import LeanPractice.PathOverlap.Internal.FinitePartition
import LeanPractice.PathOverlap.Internal.CountableWeightedSumLog
import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarsePairCoefficient
import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseBlockPenalty
import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergy
import LeanPractice.PathOverlap.Frozen.Revised.OriginalFreeEnergySpec
import Drafts.PathOverlap.Frozen.CoarseBlockPenaltyWalkAverage
import Drafts.PathOverlap.Frozen.OriginalBlockQuadraticMoments
import Drafts.PathOverlap.Frozen.LibraryPointToPlanePartitionFunctionComparison
import DirectedPolymer.ReferenceWalk.CoarseLatticeCell
import DirectedPolymer.Frozen.TiltedBlocksAndDisorder.FixedPathBlock
import DirectedPolymer.Frozen.FreeEnergyLimits.OriginalExpectedLimit
import DirectedPolymer.Frozen.CoarseGraining.SmallWeightedPartitionFunction
import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricSubgaussian
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Small positive temperatures in the low-dimensional branch of the Path Overlap appendix.
The two-dimensional argument uses Lacoin, arXiv:0901.0699v3, (4.35)–(4.64),
and the fixed DirectedPolymer weighted partition criterion. The private lemmas
adapt earlier block calculations in this formalization.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal

open LeanPractice.PathOverlap.Internal.LibraryComparison

private theorem selected_law {d : ℕ+} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun t : ℝ => Real.exp (β * t)) ν)
    (n : ℕ+) (a x : LatticeSite d.val) (r : ℕ) (s : WalkSteps d.val n.val) :
    let D := coarseSpaceTimeBlock n 1 a r
    let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d.val => ν)
    let X := fun (p : ↥D) (η : (ℕ+ × LatticeSite d.val) → ℝ) => η p.val
    let S := fun i : ↥(Finset.Icc (1 : ℕ+) n) =>
      x + walkPositionAt (d := d.val) d.property s i.val.val (Finset.mem_Icc.mp i.property).2
    let T := coarseVisitedBlockSites n 1 a r S
    let Q := P.withDensity (fun η => ENNReal.ofReal
      (finiteEnvironmentTiltDensity ν β hExp T (fun p => X p η)))
    let G := DirectedPolymer.pathTiltedDisorderMeasure (d := d) ν β hExp P
      (fun j η => η j) 0 n.val (Nat.zero_le _) x (encodedWalk (d := d) s)
    IsProbabilityMeasure Q ∧
      IdentDistrib (fun η p => X p η) (fun η p => X p η) G Q := by
  intro D P X S T Q G
  have law (j : ℕ+ × LatticeSite d.val) : IdentDistrib (fun η => η j) id P ν :=
    ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite d.val => ν) j).trans
        Measure.map_id.symm⟩
  have ind : iIndepFun (fun (j : ℕ+ × LatticeSite d.val) η => η j) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite d.val => ν)
      (X := fun _ (r : ℝ) => r) (fun _ => measurable_id)
  let v := encodedWalk (d := d) s
  obtain ⟨_, hprob, hdist⟩ := DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure
    (d := d) ν β hExp P (fun j η => η j) ind law 0 n.val (Nat.zero_le _) x v D
  have hn : (1 : ℕ+).val * n.val ≤ n.val := (one_mul n.val).le
  let R := fun i : ↥(Finset.Icc (1 : ℕ+) n) =>
    DirectedPolymer.pathPosition (d := d) 0 n.val x v
      ⟨((1 : ℕ+).val - 1) * n.val + i.val.val, Nat.zero_le _, by
        simp only [show (1 : ℕ+).val = 1 from rfl, Nat.sub_self, zero_mul, zero_add]
        exact (Finset.mem_Icc.mp i.property).2⟩
  have hR : R = S := by
    funext i
    let hi : i.val.val ≤ n.val := (Finset.mem_Icc.mp i.property).2
    have eq := encoded_position (d := d) s i.val.val hi
    unfold R S
    simp only [show (1 : ℕ+).val = 1 from rfl, Nat.sub_self, zero_mul, zero_add]
    refine Eq.trans ?_ (congrArg (fun y : LatticeSite d.val => x + y) eq)
    simp only [DirectedPolymer.pathPosition, v, zero_add]
  have hQ : (P.withDensity fun η => ENNReal.ofReal
      (DirectedPolymer.finiteEnvironmentTiltDensity (fun _ : ↥D => ν)
        (Finset.univ.filter (fun p : ↥D =>
          p.val ∈ DirectedPolymer.spineSites (d := d) 0 n.val (Nat.zero_le _) x v))
        (fun _ => β) (fun _ _ => hExp) (fun p => X p η))) = Q := by
    unfold Q T
    rw [← hR]
    apply congrArg (fun f => P.withDensity f)
    funext η
    exact congrArg ENNReal.ofReal
      (finiteEnvironmentTiltDensity_filter_spineSites (d := d) n 1 n.val hn a r x v
        ν β hExp (fun p => X p η))
  rw [← hQ]
  exact ⟨hprob, hdist⟩

/-- The weighted partition integral uses only expectations of the penalty under
the selected-site laws. No smallness estimate is used. -/
private theorem weighted_partition_integral (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun t : ℝ => Real.exp (β * t)) ν)
    (K : ℝ) (hK : 0 ≤ K) (C₆ C₇ : ℝ) (h₆ : 0 < C₆) (h₇ : 0 < C₇)
    (n : ℕ+) (hn : 1 < n.val) (a x : LatticeSite 2) :
    let r := ⌊C₆ * Real.sqrt (n.val : ℝ)⌋₊
    let D := coarseSpaceTimeBlock n 1 a r
    let V := fun p q : ↥D => coarsePairCoefficient n hn C₆ C₇ h₆ h₇ p.val q.val
    let S := fun (s : WalkSteps 2 n.val) (i : ↥(Finset.Icc (1 : ℕ+) n)) =>
      x + walkPositionAt (by decide) s i.val.val (Finset.mem_Icc.mp i.property).2
    let T := fun s => coarseVisitedBlockSites n 1 a r (S s)
    let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite 2 => ν)
    let X := fun (p : ↥D) (η : (ℕ+ × LatticeSite 2) → ℝ) => η p.val
    let Q := fun s => P.withDensity (fun η => ENNReal.ofReal
      (finiteEnvironmentTiltDensity ν β hExp (T s) (fun p => X p η)))
    let U := fun η => ∑ p : ↥D, ∑ q : ↥D, V p q * X p η * X q η
    let weight := fun η => Real.exp (coarseBlockPenalty K (U η))
    (∫⁻ η, ENNReal.ofReal (weight η) * DirectedPolymer.normalizedPointToPlanePartitionFunction
      (DirectedPolymer.simpleSymmetricStepDistribution 2) ν β hExp η 0 n.val
        (Nat.zero_le _) x ∂P) =
      ENNReal.ofReal ((∑ s : WalkSteps 2 n.val, ∫ η, weight η ∂(Q s)) / (4 : ℝ) ^ n.val) := by
  intro r D V S T P X Q U weight
  let A := fun y : ↥D → ℝ => ∑ p : ↥D, ∑ q : ↥D, V p q * y p * y q
  let W := fun y => Real.exp (coarseBlockPenalty K (A y))
  have heval (p : ↥D) : Measurable (fun y : ↥D → ℝ => y p) := measurable_pi_apply p
  have hA : Measurable A :=
    Finset.measurable_sum _ fun p _ => Finset.measurable_sum _ fun q _ =>
      ((heval p).const_mul (V p q)).mul (heval q)
  have hW : Measurable W := (Measurable.ite
    (measurableSet_lt measurable_const hA) measurable_const measurable_const).exp
  have hX : Measurable (fun η p => X p η) :=
    Measurable.of_eval fun p => measurable_pi_apply p.val
  have hw : Measurable weight := hW.comp hX
  have hpos (η) : 0 ≤ weight η := (Real.exp_pos _).le
  refine (lintegral_weighted_walk_eq_sum (d := 2) ν β hExp P n.val x weight hw).trans ?_
  rw [ENNReal.ofReal_div_of_pos (pow_pos (by norm_num) _),
    ENNReal.ofReal_sum_of_nonneg (fun s _ => integral_nonneg hpos)]
  have hc : (↑(2 * (2 : ℕ+).val) : ℝ≥0∞) = ENNReal.ofReal 4 := by
    change ((4 : ℕ) : ℝ≥0∞) = _
    norm_num
  rw [hc, ENNReal.ofReal_pow (by norm_num), div_eq_mul_inv, ENNReal.inv_pow, mul_comm]
  apply congrArg (fun t => t * _)
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨hprob, hd⟩ := selected_law (d := 2) ν β hExp n a x r s
  have : IsProbabilityMeasure (Q s) := hprob
  have hi : Integrable weight (Q s) := by
    refine (integrable_const (1 : ℝ)).mono' hw.aestronglyMeasurable
      (.of_forall fun η => ?_)
    rw [Real.norm_of_nonneg (hpos η)]
    apply Real.exp_le_one_iff.mpr
    unfold coarseBlockPenalty
    split
    · exact neg_nonpos.mpr hK
    · exact le_rfl
  exact (hd.comp hW.ennreal_ofReal).lintegral_eq.trans
    (ofReal_integral_eq_lintegral_ofReal hi (.of_forall hpos)).symm

private theorem cell_closed_start_distance (l : ℕ+) (i x : LatticeSite 2)
    (hx : x ∈ DirectedPolymer.coarseLatticeCell (d := 2) l i) :
    ∀ j : Fin 2,
      |(x j : ℝ) - (((l.val : ℤ) * i j : ℤ) : ℝ)| ≤
        Real.sqrt ((l ^ 2 : ℕ+).val : ℝ) := by
  intro j
  have hlo : (l.val : ℤ) * i j ≤ x j := (hx j).1
  have hhi : x j < (l.val : ℤ) * (i j + 1) := (hx j).2
  have hloR : (l.val : ℝ) * (i j : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hlo
  have hhiR : (x j : ℝ) < (l.val : ℝ) * ((i j : ℝ) + 1) := by exact_mod_cast hhi
  have hs : Real.sqrt ((l ^ 2 : ℕ+).val : ℝ) = (l.val : ℝ) := by
    change Real.sqrt ((l.val ^ 2 : ℕ) : ℝ) = _
    rw [Nat.cast_pow, Real.sqrt_sq_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hs]
  push_cast
  rw [abs_of_nonneg (sub_nonneg.mpr hloR)]
  nlinarith only [hhiR]

/-- Bound the cost of the reciprocal weight under the original law.
The law has no exponential-moment premise because its actual second moment
already supplies the required L2 coordinate moments for this original-law cost. -/
private theorem original_block_one_inverse_cost
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν) = 0)
    (hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (l : ℕ+) (hn : 1 < (l ^ 2 : ℕ+).val)
    (K C₆ C₇ : ℝ) (hK : 1 ≤ K) (h₆ : 1 ≤ C₆) (h₇ : 1 ≤ C₇)
    (i : LatticeSite 2) :
    let n : ℕ+ := l ^ 2
    let a : LatticeSite 2 := fun j => (l.val : ℤ) * i j
    let r := ⌊C₆ * Real.sqrt (n.val : ℝ)⌋₊
    let D := coarseSpaceTimeBlock n 1 a r
    let V := fun p q : ↥D => coarsePairCoefficient n hn C₆ C₇
      (zero_lt_one.trans_le h₆) (zero_lt_one.trans_le h₇) p.val q.val
    let U := fun η : (ℕ+ × LatticeSite 2) → ℝ =>
      ∑ p : ↥D, ∑ q : ↥D, V p q * η p.val * η q.val
    let weight := fun η => Real.exp (coarseBlockPenalty K (U η))
    Measurable weight ∧ (∀ η, 0 < weight η) ∧
      (∫⁻ η, ENNReal.ofReal (weight η) ^ (-(1 / 2 : ℝ) / (1 - 1 / 2))
        ∂Measure.infinitePi (fun _ : ℕ+ × LatticeSite 2 => ν)) ≤ ENNReal.ofReal 2 ∧
      ∀ x ∈ DirectedPolymer.coarseLatticeCell (d := 2) l i,
        ∀ j : Fin 2, |(x j : ℝ) - (a j : ℝ)| ≤ Real.sqrt (n.val : ℝ) := by
  intro n a r D V U weight
  let Ω := (ℕ+ × LatticeSite 2) → ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ+ × LatticeSite 2 => ν)
  let X : ↥D → Ω → ℝ := fun p η => η p.val
  have hLaw (p : ↥D) : IdentDistrib (X p) id P ν :=
    ⟨(measurable_pi_apply p.val).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite 2 => ν) p.val).trans
        Measure.map_id.symm⟩
  have hfull : iIndepFun (fun j (η : Ω) => η j) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite 2 => ν)
      (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  have hi : iIndepFun X P := hfull.precomp Subtype.val_injective
  have hsq : Integrable (fun x : ℝ => x ^ 2) ν :=
    Integrable.of_integral_ne_zero (by rw [hsecond]; exact one_ne_zero)
  have hνLp : MemLp (id : ℝ → ℝ) 2 ν :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hsq
  have hLp (p : ↥D) : MemLp (X p) 2 P := (hLaw p).memLp_iff.mpr hνLp
  have hm (p : ↥D) : (∫ η, X p η ∂P) = 0 := (hLaw p).integral_eq.trans hmean
  have hs (p : ↥D) : (∫ η, (X p η) ^ 2 ∂P) ≤ 1 := by
    have he := ((hLaw p).comp (by fun_prop : Measurable (fun x : ℝ => x ^ 2))).integral_eq
    exact he.trans_le hsecond.le
  have hr : (r : ℝ) ≤ C₆ * Real.sqrt (n.val : ℝ) :=
    Nat.floor_le (mul_nonneg (zero_le_one.trans h₆) (Real.sqrt_nonneg _))
  have moments := LeanPractice.PathOverlap.coarse_block_quadratic_original_moments n 1 hn a r C₆ C₇ h₆ h₇ hr
    Ω P X hi hLp hm hs
  have hU : Measurable U := by
    dsimp only [U, X]
    fun_prop
  have hpen : Measurable (fun η => coarseBlockPenalty K (U η)) := by
    unfold coarseBlockPenalty
    exact measurable_const.ite (measurableSet_lt measurable_const hU) measurable_const
  refine ⟨Real.measurable_exp.comp hpen, fun _ => Real.exp_pos _, ?_, ?_⟩
  · exact inverse_penalty_cost P U moments.1 moments.2.2.1
      (moments.2.2.2.2.trans (by norm_num)) K hK
  · intro x hx
    exact cell_closed_start_distance l i x hx

/-- One choice of the penalty level and square length works for every cell and start. -/
private theorem common_parameters_and_weight (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ δ / 3 + Real.exp (-K) + 10 * Real.exp (-2 * K ^ 2) ≤ δ ∧
    ∀ (C₆ C₇ : ℝ) (h₆ : 1 ≤ C₆) (h₇ : 1 ≤ C₇)
      (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (hmean : (∫ t : ℝ, t ∂ν) = 0) (hsecond : (∫ t : ℝ, t ^ 2 ∂ν) = 1)
      (β : ℝ) (hβ : 0 < β) (hExp : Integrable (fun t : ℝ => Real.exp (β * t)) ν),
      ∃ l : ℕ+, ∃ hn : 1 < (l ^ 2 : ℕ+).val,
      let n : ℕ+ := l ^ 2
      2 * Real.exp (K ^ 2) ≤ β ^ 2 * Real.sqrt (Real.log (n.val : ℝ)) / (800 * C₆ * C₇) ∧
      ∀ i : LatticeSite 2,
        let a : LatticeSite 2 := fun j => (l.val : ℤ) * i j
        let r := ⌊C₆ * Real.sqrt (n.val : ℝ)⌋₊
        let D := coarseSpaceTimeBlock n 1 a r
        let V := fun p q : ↥D => coarsePairCoefficient n hn C₆ C₇
          (zero_lt_one.trans_le h₆) (zero_lt_one.trans_le h₇) p.val q.val
        let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite 2 => ν)
        let X := fun (p : ↥D) (η : (ℕ+ × LatticeSite 2) → ℝ) => η p.val
        let U := fun η => ∑ p : ↥D, ∑ q : ↥D, V p q * X p η * X q η
        let g := fun η => Real.exp (coarseBlockPenalty K (U η))
        Measurable g ∧ (∀ η, 0 < g η) ∧
        (∫⁻ η, ENNReal.ofReal (g η) ^ (-(1 / 2 : ℝ) / (1 - 1 / 2)) ∂P) ≤ ENNReal.ofReal 2 ∧
        ∀ x : LatticeSite 2, x ∈ DirectedPolymer.coarseLatticeCell (d := 2) l i →
          let S := fun (s : WalkSteps 2 n.val) (j : ↥(Finset.Icc (1 : ℕ+) n)) =>
            x + walkPositionAt (by decide) s j.val.val (Finset.mem_Icc.mp j.property).2
          let T := fun s => coarseVisitedBlockSites n 1 a r (S s)
          let Q := fun s => P.withDensity (fun η => ENNReal.ofReal
            (finiteEnvironmentTiltDensity ν β hExp (T s) (fun p => X p η)))
          (∀ j : Fin 2, |(x j : ℝ) - (a j : ℝ)| ≤ Real.sqrt (n.val : ℝ)) ∧
          (∫⁻ η, ENNReal.ofReal (g η) * DirectedPolymer.normalizedPointToPlanePartitionFunction
            (DirectedPolymer.simpleSymmetricStepDistribution 2) ν β hExp η 0 n.val
            (Nat.zero_le _) x ∂P) =
            ENNReal.ofReal ((∑ s : WalkSteps 2 n.val, ∫ η, g η ∂(Q s)) / (4 : ℝ) ^ n.val) := by
  obtain ⟨K, hK, hcost⟩ := choose_penalty_level δ hδ
  refine ⟨K, hK, hcost, ?_⟩
  intro C₆ C₇ h₆ h₇ ν _ hmean hsecond β hβ hExp
  obtain ⟨l, hn, hscale⟩ := choose_square_block β K C₆ C₇ hβ
    (zero_lt_one.trans_le h₆) (zero_lt_one.trans_le h₇)
  refine ⟨l, hn, hscale, ?_⟩
  intro i a r D V P X U g
  obtain ⟨hm, hp, hc, hx⟩ := original_block_one_inverse_cost
    ν hmean hsecond l hn K C₆ C₇ hK h₆ h₇ i
  refine ⟨hm, hp, hc, ?_⟩
  intro x hcell S T Q
  exact ⟨hx x hcell, weighted_partition_integral ν β hExp K
    (zero_le_one.trans hK) C₆ C₇ (zero_lt_one.trans_le h₆)
    (zero_lt_one.trans_le h₇) (l ^ 2) hn a x⟩

/-- The library criterion and the manuscript use the same normalized free energy. -/
private theorem weighted_criterion :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
        (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
        (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
        (β : AdmissibleTemperature ν)
        (l n : ℕ+) (_hn : n.val ≤ l.val ^ 2)
        (g : LatticeSite 2 → ((ℕ+ × LatticeSite 2) → ℝ) → ℝ)
        (_hm : ∀ i, Measurable (g i))
        (_hp : ∀ i η, 0 < g i η),
      let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite 2 => ν)
      (∀ i, (∫⁻ η, ENNReal.ofReal (g i η) ^ (-(1 / 2 : ℝ) / (1 - 1 / 2)) ∂P) ≤
        ENNReal.ofReal 2) →
      (∀ i, ∀ x ∈ DirectedPolymer.coarseLatticeCell (d := 2) l i,
        (∫⁻ η, ENNReal.ofReal (g i η) *
          DirectedPolymer.normalizedPointToPlanePartitionFunction
            (DirectedPolymer.simpleSymmetricStepDistribution 2) ν β.val β.property.2 η
            0 n.val (Nat.zero_le _) x ∂P) ≤ ENNReal.ofReal δ) →
      normalizedFreeEnergy (by decide : 0 < 2) ν hmean hsecond hexp β < 0 := by
  obtain ⟨δ, hδ, hcriterion⟩ :=
    DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction
      2 1 zero_lt_one (1/2) 2 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro ν _ hmean hsecond hexp β l n hn g hm hp P hi hw
  let D : ℕ+ := 2
  let p := DirectedPolymer.simpleSymmetricStepDistribution D
  let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  have hAbs : Integrable (fun r : ℝ => |r|) ν :=
    (Internal.integrable_id_of_second_moment_one ν hsecond).abs
  have hneg := (hcriterion p (DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF D)
    ν β.val β.property.2 hAbs l n hn g hm hp hi hw).2
  let Ω := (ℕ+ × LatticeSite 2) → ℝ
  let ω := fun j (η : Ω) => η j
  have hLaw : ∀ j, IdentDistrib (ω j) id P ν :=
    fun j => ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite 2 => ν) j).trans
        Measure.map_id.symm⟩
  have hInd : iIndepFun ω P :=
    iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite 2 => ν)
      (X := fun _ (r : ℝ) => r) (fun _ => measurable_id)
  have hf := (originalFreeEnergy_spec (by decide : 0 < 2) ν hmean hsecond hexp Ω
    P ω hInd hLaw β).1
  have ht := (DirectedPolymer.original_expected_log_partition_function_tendsto p ν
    β.val β.property.2 hAbs P ω hLaw hInd).2 0
  have heq : originalFreeEnergy (by decide : 0 < 2) ν hmean hsecond hexp β =
      DirectedPolymer.normalizedFreeEnergy p ν β.val β.property.2 hAbs + cgf id ν β.val := by
    refine tendsto_nhds_unique hf (ht.congr' (Eventually.of_forall fun N => ?_))
    unfold originalFiniteFreeEnergy
    congr 1
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun η => ?_
    have h := library_pointToPlanePartitionFunction_eq_partitionFunction (d := D)
      b (fun j => ω j η) N.val
    exact congrArg Real.log ((congrArg ENNReal.toReal h).trans
      (ENNReal.toReal_ofReal (Internal.partitionFunction_pos D.property b _ _).le))
  unfold normalizedFreeEnergy
  rw [heq, add_sub_cancel_right]
  exact hneg

public section

theorem normalized_free_energy_neg_for_small_temperature_of_dimension_le_two : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (_hd2 : d ≤ 2),
  ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : AdmissibleTemperature ν, β.val ≤ β₀ →
      normalizedFreeEnergy hd ν hmean hsecond hexp β < 0
) := by
  intro ν _ hmean hsecond hexp d hd hd₂
  have hcases : d = 1 ∨ d = 2 := by omega
  rcases hcases with rfl | rfl
  · exact LowTemperature.normalized_free_energy_neg_for_small_temperature_dimension_one
      ν hmean hsecond hexp
  -- The tolerance and penalty are fixed before the temperature and block length.
  obtain ⟨δ, hδ, criterion⟩ := weighted_criterion
  obtain ⟨K, hK, hcost, hscale⟩ :=
    common_parameters_and_weight δ hδ
  obtain ⟨A, hA, B, hB, chooseβ⟩ :=
    LeanPractice.PathOverlap.exists_near_zero_coarse_block_penalty_walk_average.{0} (δ / 3) (by positivity)
  obtain ⟨ε, hε, useβ⟩ := chooseβ ν hmean hsecond hexp
  refine ⟨ε / 2, by positivity, ?_⟩
  intro β hβ
  obtain ⟨hExp, havg⟩ := useβ β.val β.property.1 (by linarith only [hβ, hε])
  obtain ⟨l, hn, hlen, hg⟩ := hscale A B hA hB ν hmean hsecond β.val β.property.1 hExp
  let n : ℕ+ := l ^ 2
  let a := fun (i : LatticeSite 2) (j : Fin 2) => (l.val : ℤ) * i j
  let r := ⌊A * Real.sqrt (n.val : ℝ)⌋₊
  let D := fun i => coarseSpaceTimeBlock n 1 (a i) r
  let V := fun i (p q : ↥(D i)) => coarsePairCoefficient n hn A B
    (zero_lt_one.trans_le hA) (zero_lt_one.trans_le hB) p.val q.val
  let Ω := (ℕ+ × LatticeSite 2) → ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ+ × LatticeSite 2 => ν)
  let U := fun i (η : Ω) => ∑ p : ↥(D i), ∑ q : ↥(D i), V i p q * η p.val * η q.val
  let g := fun i η => Real.exp (coarseBlockPenalty K (U i η))
  refine criterion ν hmean hsecond hexp β l n ?_ g
    (fun i => (hg i).1) (fun i => (hg i).2.1) (fun i => (hg i).2.2.1) ?_
  · simp [n]
  intro i x hx
  obtain ⟨hstart, hid⟩ := (hg i).2.2.2 x hx
  let X : ↥(D i) → Ω → ℝ := fun p η => η p.val
  have hLaw (p : ↥(D i)) : IdentDistrib (X p) id P ν :=
    ⟨(measurable_pi_apply p.val).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite 2 => ν) p.val).trans
        Measure.map_id.symm⟩
  have hfull : iIndepFun (fun j (η : Ω) => η j) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite 2 => ν)
      (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  have hi : iIndepFun X P := hfull.precomp Subtype.val_injective
  have hsmall := (havg K (zero_le_one.trans hK) A B le_rfl le_rfl n 1 hn
    (a i) x hstart Ω P X hi hLaw).2 hlen
  exact hid.trans_le (ENNReal.ofReal_le_ofReal (hsmall.trans hcost))

end
end LeanPractice.PathOverlap.Providers
