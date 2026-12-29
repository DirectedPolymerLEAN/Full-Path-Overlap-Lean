module

public import LeanPractice.PathOverlap.Internal.FirstMomentSuprema
public import Drafts.PathOverlap.Frozen.ExpectedPartitionFunctionMaxComparison
public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
import LeanPractice.PathOverlap.Internal.FinitePartitionMaxima
import Mathlib.Tactic

/-! Infinite first moments of the actual partition suprema under strong disorder.
The strict collision condition is supplied separately in the appendix proof. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
namespace LeanPractice.PathOverlap.Internal
public section
universe u
variable {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)

theorem monotone_normalizedPartitionFunctionMax (ω : ℕ+ × LatticeSite d → ℝ) :
    Monotone (fun N => normalizedPartitionFunctionMax hd ν β hExp ω N) := by
  intro N M hNM
  change normalizedPartitionFunctionMax hd ν β hExp ω N ≤ normalizedPartitionFunctionMax hd ν β hExp ω M
  obtain ⟨n, hn, heq⟩ := (normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω N).1.2.1
  change normalizedPartitionFunction hd ν β hExp ω n = normalizedPartitionFunctionMax hd ν β hExp ω N at heq
  rw [← heq]
  exact (normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω M).1.1 n (hn.trans hNM)

theorem monotone_normalizedPointToPointPartitionFunctionMax (ω : ℕ+ × LatticeSite d → ℝ) :
    Monotone (fun N => normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N) := by
  intro N M hNM
  change normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N ≤ normalizedPointToPointPartitionFunctionMax hd ν β hExp ω M
  obtain ⟨n, hn, x, heq⟩ := (normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω N).1.2.2.2
  change normalizedPointToPointPartitionFunction hd ν β hExp ω n x =
    normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N at heq
  rw [← heq]
  exact (normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω M).1.2.2.1 n (hn.trans hNM) x

theorem iSup_plane_max_eq_iSup_partition (ω : ℕ+ × LatticeSite d → ℝ) :
    (⨆ N : ℕ, ENNReal.ofReal (normalizedPartitionFunctionMax hd ν β hExp ω N)) =
      ⨆ n : ℕ, ENNReal.ofReal (normalizedPartitionFunction hd ν β hExp ω n) := by
  apply le_antisymm
  · refine iSup_le fun N => ?_
    obtain ⟨n, hn, heq⟩ := (normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω N).1.2.1
    change normalizedPartitionFunction hd ν β hExp ω n = normalizedPartitionFunctionMax hd ν β hExp ω N at heq
    rw [← heq]
    exact le_iSup (fun n => ENNReal.ofReal (normalizedPartitionFunction hd ν β hExp ω n)) n
  · exact iSup_le fun n => le_iSup_of_le n (ENNReal.ofReal_le_ofReal
      ((normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω n).1.1 n le_rfl))

theorem iSup_point_max_eq_iSup_endpoint (ω : ℕ+ × LatticeSite d → ℝ) :
    (⨆ N : ℕ, ENNReal.ofReal (normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N)) =
      ⨆ n : ℕ, ⨆ x : LatticeSite d,
        ENNReal.ofReal (normalizedPointToPointPartitionFunction hd ν β hExp ω n x) := by
  apply le_antisymm
  · refine iSup_le fun N => ?_
    obtain ⟨n, hn, x, heq⟩ := (normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω N).1.2.2.2
    change normalizedPointToPointPartitionFunction hd ν β hExp ω n x =
      normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N at heq
    rw [← heq]
    exact le_iSup_of_le n (le_iSup_of_le x le_rfl)
  · refine iSup_le fun n => iSup_le fun x => ?_
    exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal
      ((normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω n).1.2.2.1 n le_rfl x))

theorem lintegral_partition_supremum_eq_top_of_strong_disorder
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hs : StrongDisorder hd ν β hExp P ω) :
    (∫⁻ z, ⨆ n : ℕ, ENNReal.ofReal (normalizedPartitionFunction hd ν β hExp (fun j => ω j z) n) ∂P) = ⊤ := by
  exact lintegral_iSup_ofReal_eq_top_of_integral_one_tendsto_zero P
    (fun n z => normalizedPartitionFunction hd ν β hExp (fun j => ω j z) n)
    (integrable_normalizedPartitionFunction hd ν β hExp P ω hi hLaw)
    (fun n z => (normalizedPartitionFunction_pos hd ν β hExp (fun j => ω j z) n).le)
    (integral_normalizedPartitionFunction hd ν β hExp P ω hi hLaw) hs

theorem lintegral_point_maximum_supremum_eq_top_of_strong_disorder
    (hd3 : 3 ≤ d)
    (hχG : 1 < normalizedDisorderWeightVariance ν β hExp * walkCollisionGreenFunction hd)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hs : StrongDisorder hd ν β hExp P ω) :
    (∫⁻ z, ⨆ N : ℕ, ENNReal.ofReal
      (normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N) ∂P) = ⊤ := by
  obtain ⟨C, hC, hcomp⟩ := expected_normalized_partition_function_max_le_point_to_point_max.{u} ν β hExp d hd hd3 hχG
  let f := fun n z => normalizedPartitionFunctionMax hd ν β hExp (fun j => ω j z) (n + 1)
  let g := fun n z => normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) (n + 1)
  have hf (n : ℕ) : Integrable (f n) P := integrable_normalizedPartitionFunctionMax hd ν β hExp P ω hi hLaw (n + 1)
  have hg (n : ℕ) : Integrable (g n) P := integrable_normalizedPointToPointPartitionFunctionMax hd ν β hExp P ω hi hLaw (n + 1)
  have hfn (n : ℕ) (z : Ω) : 0 ≤ f n z := normalizedPartitionFunctionMax_nonneg hd ν β hExp (fun j => ω j z) (n + 1)
  have hgn (n : ℕ) (z : Ω) : 0 ≤ g n z := normalizedPointToPointPartitionFunctionMax_nonneg hd ν β hExp (fun j => ω j z) (n + 1)
  have hmono (z : Ω) : Monotone (fun n => f n z) :=
    (monotone_normalizedPartitionFunctionMax hd ν β hExp (fun j => ω j z)).comp (fun n m hnm => Nat.add_le_add_right hnm 1)
  have hb (n : ℕ) : (∫ z, f n z ∂P) ≤ C * (∫ z, g n z ∂P) :=
    (hcomp Ω P ω hi hLaw ⟨n + 1, Nat.zero_lt_succ n⟩).2.2
  have hcmp := lintegral_iSup_ofReal_le_mul_of_integral_le P f g hf hg hfn hgn hmono C hC.le hb
  have htop := lintegral_partition_supremum_eq_top_of_strong_disorder hd ν β hExp P ω hi hLaw hs
  have hdom : (∫⁻ z, ⨆ n : ℕ, ENNReal.ofReal
      (normalizedPartitionFunction hd ν β hExp (fun j => ω j z) n) ∂P) ≤
      ∫⁻ z, ⨆ n : ℕ, ENNReal.ofReal (f n z) ∂P :=
    lintegral_mono fun z => iSup_le fun n => le_iSup_of_le n (ENNReal.ofReal_le_ofReal
      ((normalizedPartitionFunctionMaxima_spec d hd ν β hExp (fun j => ω j z) (n + 1)).1.1 n (Nat.le_succ n)))
  have hfTop : (∫⁻ z, ⨆ n : ℕ, ENNReal.ofReal (f n z) ∂P) = ⊤ :=
    top_unique (htop ▸ hdom)
  rw [hfTop] at hcmp
  have hgTop : (∫⁻ z, ⨆ n : ℕ, ENNReal.ofReal (g n z) ∂P) = ⊤ := by
    by_contra hfinite
    exact (not_le_of_gt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hfinite))) hcmp
  apply top_unique
  rw [← hgTop]
  exact lintegral_mono fun z => iSup_le fun n => le_iSup_of_le (n + 1) le_rfl

theorem lintegral_endpoint_supremum_eq_top_of_strong_disorder
    (hd3 : 3 ≤ d)
    (hχG : 1 < normalizedDisorderWeightVariance ν β hExp * walkCollisionGreenFunction hd)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hs : StrongDisorder hd ν β hExp P ω) :
    (∫⁻ z, ⨆ n : ℕ, ⨆ x : LatticeSite d,
      ENNReal.ofReal (normalizedPointToPointPartitionFunction hd ν β hExp (fun j => ω j z) n x) ∂P) = ⊤ := by
  have h := lintegral_point_maximum_supremum_eq_top_of_strong_disorder hd ν β hExp hd3 hχG P ω hi hLaw hs
  simpa only [iSup_point_max_eq_iSup_endpoint hd ν β hExp] using h

end
end LeanPractice.PathOverlap.Internal
