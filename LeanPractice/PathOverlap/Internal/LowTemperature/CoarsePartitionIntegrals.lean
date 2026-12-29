module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.NormalizedCoarsePartitionFunction
public import LeanPractice.PathOverlap.Internal.LowTemperature.PathDensityIdentity
import LeanPractice.PathOverlap.Internal.LowTemperature.FiniteProductTiltBasic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Finite integration of the contributions of paths in specified cells.
This is the fixed-walk density calculation of Lacoin, arXiv:0901.0699v3,
p. 17, (4.41)–(4.44), using the existing path density on physical times.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal

namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (n l : ℕ+) (m : ℕ) (Y : ↥(Finset.Icc (1 : ℕ) m) → LatticeSite d)

include hi hLaw

theorem integral_mul_coarse_partition_eq_sum_path_integrals
    (g : Ω → ℝ) (hg : AEStronglyMeasurable g P)
    {c : ℝ} (hgc : ∀ᵐ z ∂P, ‖g z‖ ≤ c) :
    let T : Finset (WalkSteps d (n.val * m)) := Finset.univ.filter fun s =>
      ∀ k : ↥(Finset.Icc (1 : ℕ) m),
        walkPositionAt hd s (n.val * k.val)
          (Nat.mul_le_mul_left n.val (Finset.mem_Icc.mp k.property).2) ∈
          coarseLatticeCell l (Y k)
    let B : WalkSteps d (n.val * m) → Finset (ℕ+ × LatticeSite d) :=
      fun s => Finset.univ.image
        (fun k : ↥(Finset.Icc (1 : ℕ) (n.val * m)) =>
          ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
            (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
            walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))
    let Z : Ω → ℝ := fun z =>
      normalizedCoarsePartitionFunction hd ν β hExp (fun j => X j z) n l m Y
    Integrable (fun z => g z * Z z) P ∧
      (∫ z, g z * Z z ∂P) =
        (∑ s ∈ T, ∫ z, g z ∂P.withDensity (fun w => ENNReal.ofReal
          (finiteEnvironmentTiltDensity ν β hExp (B s) (fun j => X j w)))) /
            (2 * (d : ℝ)) ^ (n.val * m) := by
  intro T B Z
  let D : WalkSteps d (n.val * m) → Ω → ℝ :=
    fun s z => finiteEnvironmentTiltDensity ν β hExp (B s) (fun j => X j z)
  have hD (s : WalkSteps d (n.val * m)) : Integrable (D s) P :=
    integrable_finiteEnvironmentTiltDensity ν β hExp P X hi hLaw (B s)
  have hmul (s : WalkSteps d (n.val * m)) (_ : s ∈ T) :
      Integrable (fun z => g z * D s z) P :=
    (hD s).bdd_mul hg hgc
  have hsum : (fun z => g z * Z z) =
      fun z => (∑ s ∈ T, g z * D s z) / (2 * (d : ℝ)) ^ (n.val * m) := by
    funext z
    unfold Z normalizedCoarsePartitionFunction
    rw [← Finset.sum_filter, ← mul_div_assoc, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg (g z * ·)
      (finiteEnvironmentTiltDensity_path_eq_scaled_weight hd ν β hExp (fun j => X j z) s).symm
  rw [hsum]
  refine ⟨(integrable_finsetSum _ hmul).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ hmul]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  have hp (w : Ω) : 0 ≤ D s w :=
    (finiteEnvironmentTiltDensity_pos ν β hExp (B s) (fun j => X j w)).le
  have hf : AEMeasurable (fun w => ENNReal.ofReal (D s w)) P :=
    (hD s).aemeasurable.ennreal_ofReal
  have ht : ∀ᵐ w ∂P, ENNReal.ofReal (D s w) < ∞ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  simpa only [ENNReal.toReal_ofReal (hp _), smul_eq_mul, mul_comm] using
    (integral_withDensity_eq_integral_toReal_smul₀ hf ht g).symm

theorem integrable_coarse_partition_and_integral :
    let T : Finset (WalkSteps d (n.val * m)) := Finset.univ.filter fun s =>
      ∀ k : ↥(Finset.Icc (1 : ℕ) m),
        walkPositionAt hd s (n.val * k.val)
          (Nat.mul_le_mul_left n.val (Finset.mem_Icc.mp k.property).2) ∈
          coarseLatticeCell l (Y k)
    let Z : Ω → ℝ := fun z =>
      normalizedCoarsePartitionFunction hd ν β hExp (fun j => X j z) n l m Y
    Integrable Z P ∧ (∫ z, Z z ∂P) = (T.card : ℝ) / (2 * (d : ℝ)) ^ (n.val * m) := by
  intro T Z
  obtain ⟨hint, heq⟩ := integral_mul_coarse_partition_eq_sum_path_integrals
    hd ν β hExp P X hi hLaw n l m Y (fun _ => 1) aestronglyMeasurable_const
      (c := 1) (.of_forall fun _ => by simp)
  simp only [one_mul] at hint heq
  refine ⟨hint, heq.trans ?_⟩
  congr 1
  calc
    _ = ∑ _s ∈ T, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro s _
      have h1 (A : Finset (ℕ+ × LatticeSite d)) :
          (∫ _z, (1 : ℝ) ∂P.withDensity (fun w => ENNReal.ofReal
            (finiteEnvironmentTiltDensity ν β hExp A (fun j => X j w)))) = 1 := by
        let _ := isProbabilityMeasure_withDensity_finiteEnvironmentTiltDensity
          ν β hExp P X hi hLaw A
        simp
      exact h1 _
    _ = _ := by simp

end
end LeanPractice.PathOverlap.Internal.LowTemperature
