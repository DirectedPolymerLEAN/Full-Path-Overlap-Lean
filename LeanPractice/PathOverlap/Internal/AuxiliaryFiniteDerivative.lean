module

public import LeanPractice.PathOverlap.Internal.AuxiliaryModelCompatibility
public import LeanPractice.PathOverlap.Internal.FiniteAffineExponentialDifferentiation
import all LeanPractice.PathOverlap.Internal.FreeEnergyOverlapAverage
import all LeanPractice.PathOverlap.Internal.FreeEnergyDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite-volume differentiation and the sum of bounded site observables. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section
universe u

@[expose] noncomputable def auxiliaryPathSlope {d : ℕ} (β t : ℝ)
    (η : ℕ × LatticeSite d → ℝ) (N : ℕ) : ℝ :=
  finiteAffineSlope (fun s : WalkSteps d N => β * ∑ k : Fin N, η (k.val, walkPosition s k))
    (fun s : WalkSteps d N => ∑ k : Fin N, boundedDisorderObservable (η (k.val, walkPosition s k))) t

theorem hasDerivAt_auxiliaryFiniteFreeEnergy_of_measurable
    {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ j, Measurable (ω j))
    (hν : Integrable id ν) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (N : ℕ+) (β : ℝ≥0) (t : ℝ) :
    HasDerivAt (auxiliaryFiniteFreeEnergy hd ν P ω hν hl N β)
      ((∫ z, auxiliaryPathSlope β t
        (fun j => ω ((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+), j.2) z) N.val ∂P) / (N.val : ℝ)) t := by
  let : NeZero d := ⟨hd.ne'⟩
  let j (s : WalkSteps d N.val) (k : Fin N.val) : ℕ+ × LatticeSite d :=
    ((⟨k.val + 1, Nat.succ_pos _⟩ : ℕ+), walkPosition s k)
  let A (s : WalkSteps d N.val) (z : Ω) := (β : ℝ) * ∑ k, ω (j s k) z
  let B (s : WalkSteps d N.val) (z : Ω) := ∑ k, boundedDisorderObservable (ω (j s k) z)
  have hmA (s : WalkSteps d N.val) : Measurable (A s) :=
    (Finset.measurable_sum _ fun k _ => hm (j s k)).const_mul _
  have hmB (s : WalkSteps d N.val) : Measurable (B s) :=
    Finset.measurable_sum _ fun k _ => continuous_boundedDisorderObservable.measurable.comp (hm (j s k))
  have hiA (s : WalkSteps d N.val) : Integrable (A s) P :=
    (integrable_finsetSum _ fun k _ => (hl (j s k)).integrable_iff.2 hν).const_mul _
  have hiH (i : ℕ+ × LatticeSite d) : Integrable (fun z => boundedDisorderObservable (ω i z)) P :=
    (integrable_const (1 : ℝ)).mono'
      (continuous_boundedDisorderObservable.measurable.comp (hm i)).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs] using abs_boundedDisorderObservable_le_one (ω i z))
  have hiB (s : WalkSteps d N.val) : Integrable (B s) P :=
    integrable_finsetSum _ fun k _ => hiH (j s k)
  have hc : 0 < (2 * (d : ℝ)) ^ N.val :=
    pow_pos (mul_pos (by norm_num) (Nat.cast_pos.2 hd)) N.val
  have hLog (r : ℝ) (z : Ω) :
      Real.log (auxiliaryPartitionFunction hd β (fun i => ω i z) N.val r) =
        finiteAffineLogSumExp (fun s => A s z) (fun s => B s z) ((2 * (d : ℝ)) ^ N.val) r := by
    apply congrArg Real.log
    apply congrArg (fun a : ℝ => a / (2 * (d : ℝ)) ^ N.val)
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [polymerPathWeight_eq_shifted]
    simp only [NNReal.coe_one, one_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hF (r : ℝ) : auxiliaryFiniteFreeEnergy hd ν P ω hν hl N β r =
      (∫ z, finiteAffineLogSumExp (fun s => A s z) (fun s => B s z)
        ((2 * (d : ℝ)) ^ N.val) r ∂P) / (N.val : ℝ) := by
    change (∫ z, Real.log (auxiliaryPartitionFunction hd β (fun i => ω i z) N.val r) ∂P) /
      (N.val : ℝ) = _
    simp_rw [hLog]
  change HasDerivAt (fun r => auxiliaryFiniteFreeEnergy hd ν P ω hν hl N β r) _ t
  simp_rw [hF]
  exact (hasDerivAt_integral_finiteAffineLogSumExp A B hmA hmB hiA hiB _ hc t).div_const _

theorem auxiliaryPathSlope_eq_marginal_sum {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (t : ℝ) (η : ℕ × LatticeSite d → ℝ) :
    let μ := ν.map (fun x => β.val * x + t * boundedDisorderObservable x)
    let γ : AdmissibleTemperature μ :=
      ⟨1, zero_lt_one, auxiliary_image_law_one_mem_integrableExpSet ν β t⟩
    auxiliaryPathSlope β.val t η N =
      ∑ k : Fin N, ∑ x ∈ Finset.univ.image (fun s : WalkSteps d N => walkPosition s k), boundedDisorderObservable (η (k.val, x)) *
        polymerMarginal hd μ γ
          (fun j => β.val * η j + t * boundedDisorderObservable (η j)) k x := by
  intro μ γ
  let ζ : ℕ × LatticeSite d → ℝ := fun j => β.val * η j + t * boundedDisorderObservable (η j)
  let H (s : WalkSteps d N) := ∑ k : Fin N, boundedDisorderObservable (η (k.val, walkPosition s k))
  let A (s : WalkSteps d N) := β.val * ∑ k : Fin N, η (k.val, walkPosition s k)
  let W (s : WalkSteps d N) := pathWeight hd μ γ ζ s
  let T := ∑ s : WalkSteps d N, W s
  let M := ∑ s : WalkSteps d N, H s * W s
  let factor := Real.exp (-(N : ℝ) * cgf id μ 1)
  have hW (s : WalkSteps d N) : W s = factor * Real.exp (A s + t * H s) := by
    change (∏ k : Fin N, Real.exp (1 * ζ (k.val, walkPosition s k) - cgf id μ 1)) = _
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    simp only [ζ, A, H, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hT : T = factor * ∑ s : WalkSteps d N, Real.exp (A s + t * H s) := by
    simp only [T, hW, Finset.mul_sum]
  have hM : M = factor * ∑ s : WalkSteps d N, H s * Real.exp (A s + t * H s) := by
    dsimp only [M]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [hW, mul_left_comm]
  have hSlope : auxiliaryPathSlope β.val t η N = M / T := by
    rw [hM, hT, mul_div_mul_left _ _ (Real.exp_pos _).ne']
    rfl
  have hTime : M = ∑ k : Fin N, ∑ s : WalkSteps d N,
      boundedDisorderObservable (η (k.val, walkPosition s k)) * W s := by
    simp only [M, H, Finset.sum_mul]
    exact Finset.sum_comm
  have hGroup (k : Fin N) :
      (∑ s : WalkSteps d N, boundedDisorderObservable (η (k.val, walkPosition s k)) * W s) / T =
        ∑ x ∈ layerSites (d := d) k,
          boundedDisorderObservable (η (k.val, x)) * polymerMarginal hd μ γ ζ k x := by
    let S := layerSites (d := d) k
    let g (s : WalkSteps d N) := boundedDisorderObservable (η (k.val, walkPosition s k)) * W s
    let q (x : LatticeSite d) := polymerMarginal hd μ γ ζ k x
    change (∑ s, g s) / T = ∑ x ∈ S, boundedDisorderObservable (η (k.val, x)) * q x
    calc
      (∑ s, g s) / T =
          (∑ x : (S : Set (LatticeSite d)),
            ∑ s : WalkSteps d N, if walkPosition s k = x.val then g s else 0) / T :=
        congrArg (· / T) (sum_by_layer k g).symm
      _ = ∑ x : (S : Set (LatticeSite d)), boundedDisorderObservable (η (k.val, x.val)) * q x.val := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        change (∑ s : WalkSteps d N, if walkPosition s k = x.val then g s else 0) / T =
          boundedDisorderObservable (η (k.val, x.val)) *
            ((∑ s : WalkSteps d N, if walkPosition s k = x.val then W s else 0) / T)
        rw [← mul_div_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : walkPosition s k = x.val
        · simp only [ite_eq_left hs]
          simp only [g, hs]
        · simp only [ite_eq_right hs, mul_zero]
      _ = ∑ x ∈ S, boundedDisorderObservable (η (k.val, x)) * q x :=
        Finset.sum_coe_sort S (fun x => boundedDisorderObservable (η (k.val, x)) * q x)
  rw [hSlope, hTime, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => hGroup k

end
end LeanPractice.PathOverlap.Internal
