module

public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFiniteFreeEnergy
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergy
public import Mathlib.Topology.Order.LeftRightNhds

public import LeanPractice.PathOverlap.Internal.FiniteFreeEnergyCompatibility
import LeanPractice.PathOverlap.Internal.NoError.LayerCost
import LeanPractice.PathOverlap.Internal.NoError.Deletion

/-!
Apply the uniform layer estimate with no additive error and transfer the
sum over horizons to the manuscript convention with first arrival at one.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem neg_normalized_free_energy_le_overlap_average_of_double_moment : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (_hmean : (∫ x, x ∂ν) = 0)
  (_hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (βmin βmax : ℝ) (hmin : 0 < βmin) (_hmax : βmin < βmax)
  (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν))
  (_h2 : Integrable (fun x : ℝ => Real.exp ((2 * βmax) * x)) ν),
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (hd : 0 < d)
      (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (hIndep : iIndepFun ω P)
      (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (β : ℝ) (hβ : β ∈ Icc βmin βmax),
    let temp : AdmissibleTemperature ν :=
      ⟨β, lt_of_lt_of_le hmin hβ.1, interior_subset (hI hβ)⟩
    ∀ (N : ℕ+),
      -normalizedFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N temp ≤
        (C / (N.val : ℝ)) *
          ∑ n : ↥(Finset.Icc (1 : ℕ) N.val),
            ∫ z, expectedIntervalOverlap (N := n.val) hd
              (⟨β, le_of_lt (lt_of_lt_of_le hmin hβ.1)⟩ : ℝ≥0)
              (fun j => ω j z) 1 n.val (Nat.le_refl 1)
              (Finset.mem_Icc.mp n.property).1 (Nat.le_refl n.val) ∂P
) := by
  intro ν _ hmean hsecond hexp βmin βmax hmin hmax hI h2
  obtain ⟨C, hC, hcost⟩ := NoError.uniform_layer_cost.{u}
    ν hmean hsecond hexp βmin βmax hmin hmax hI h2
  refine ⟨C, hC, ?_⟩
  intro d hd Ω mΩ P hP ω hIndep hLaw β hβ temp N
  let j : ℕ × LatticeSite d → ℕ+ × LatticeSite d :=
    fun a => (⟨a.1 + 1, Nat.succ_pos _⟩, a.2)
  have hj : Function.Injective j := by
    intro a b h
    apply Prod.ext
    · exact Nat.add_right_cancel (congrArg (fun a : ℕ+ × LatticeSite d => a.1.val) h)
    · exact congrArg (fun a : ℕ+ × LatticeSite d => a.2) h
  let ξ := fun a => ω (j a)
  have hξ : iIndepFun ξ P := hIndep.precomp hj
  have hL : ∀ a, IdentDistrib (ξ a) id P ν := fun a => hLaw (j a)
  have h := NoError.sum_layer_costs ν hexp temp C (hcost β hβ) d hd Ω P ξ hξ hL N.val N.property
  let H (n : ↥(Finset.Icc (1 : ℕ) N.val)) : ℝ :=
    ∫ z, expectedIntervalOverlap (N := n.val) hd
      (⟨β, le_of_lt (lt_of_lt_of_le hmin hβ.1)⟩ : ℝ≥0)
      (fun a => ω a z) 1 n.val le_rfl
      (Finset.mem_Icc.mp n.property).1 le_rfl ∂P
  have hterm (k : Fin N.val) :
      (∫ z, fullPathOverlap hd ν temp (fun a => ξ a z)
        (k.val + 1) (Nat.succ_pos _) ∂P) = H (timeIndexEquiv N.val k) := by
    exact integral_congr_ae (Eventually.of_forall fun z =>
      (expected_full_overlap_eq_pilot hd ν temp (fun a => ω a z)
        (⟨k.val + 1, Nat.succ_pos _⟩ : ℕ+)).symm)
  have hsum : (∑ k : Fin N.val, ∫ z,
      fullPathOverlap hd ν temp (fun a => ξ a z) (k.val + 1) (Nat.succ_pos _) ∂P) =
      ∑ n, H n := by
    calc
      _ = ∑ k : Fin N.val, H (timeIndexEquiv N.val k) :=
        Finset.sum_congr rfl (fun k _ => hterm k)
      _ = _ := (timeIndexEquiv N.val).sum_comp H
  calc
    -normalizedFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N temp =
        -finiteFreeEnergy hd ν P ξ hexp hL N.val temp :=
      congrArg Neg.neg (normalizedFiniteFreeEnergy_eq_pilot hd ν P ω hexp hIndep hLaw N temp)
    _ ≤ (C / (N.val : ℝ)) * ∑ k : Fin N.val,
        ∫ z, fullPathOverlap hd ν temp (fun a => ξ a z) (k.val + 1) (Nat.succ_pos _) ∂P := h
    _ = (C / (N.val : ℝ)) * ∑ n, H n :=
      congrArg (fun a : ℝ => (C / (N.val : ℝ)) * a) hsum

end
end LeanPractice.PathOverlap.Internal
