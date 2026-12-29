module

public import LeanPractice.PathOverlap.Internal.FiniteWalkKernels
public import LeanPractice.PathOverlap.NormalizedDisorder
public import LeanPractice.PathOverlap.Internal.FinitePartitionMaxima
public import LeanPractice.PathOverlap.Internal.PathConcatenation
public import LeanPractice.PathOverlap.Internal.FiniteDisorderBox
import Mathlib.Tactic

/-! Finite-support packaging of the approved normalized endpoint partition function. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
namespace LeanPractice.PathOverlap.Internal
public section

@[expose] noncomputable def endpointPartitionKernel {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) : FiniteKernel (LatticeSite d) := by
  classical
  refine AddMonoidAlgebra.ofCoeff (Finsupp.onFinset
    (Finset.univ.image (fun s : WalkSteps d N => walkPositionAt hd s N le_rfl))
    (normalizedPointToPointPartitionFunction hd ν β hExp ω N) ?_)
  intro x hx
  by_contra hnot
  apply hx
  apply normalizedPointToPointPartitionFunction_eq_zero_of_unreachable hd ν β hExp ω N x
  intro s heq
  exact hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, heq⟩)

theorem endpointPartitionKernel_coeff {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (x : LatticeSite d) :
    (endpointPartitionKernel hd ν β hExp ω N).coeff x =
      normalizedPointToPointPartitionFunction hd ν β hExp ω N x := by
  simp only [endpointPartitionKernel, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.onFinset_apply]

theorem endpointPartitionKernel_nonneg {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (x : LatticeSite d) :
    0 ≤ (endpointPartitionKernel hd ν β hExp ω N).coeff x := by
  rw [endpointPartitionKernel_coeff]
  exact normalizedPointToPointPartitionFunction_nonneg hd ν β hExp ω N x

theorem endpointPartitionKernel_walk_sum {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    endpointPartitionKernel hd ν β hExp ω N =
      ∑ s : WalkSteps d N, AddMonoidAlgebra.single (walkPositionAt hd s N le_rfl)
        (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * polymerPathWeight hd β ω s / (2 * (d : ℝ)) ^ N) := by
  classical
  ext x
  rw [endpointPartitionKernel_coeff]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  unfold normalizedPointToPointPartitionFunction pointToPointPartitionFunction
  rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp only [mul_zero, zero_div]

theorem kernelMass_endpointPartitionKernel {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    kernelMass (endpointPartitionKernel hd ν β hExp ω N) =
      normalizedPartitionFunction hd ν β hExp ω N := by
  rw [endpointPartitionKernel_walk_sum]
  simp only [map_sum, kernelMass_single]
  unfold normalizedPartitionFunction partitionFunction
  rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]

theorem endpointPartitionKernel_zero {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) : endpointPartitionKernel hd ν β hExp ω 0 = 1 := by
  classical
  ext x
  rw [endpointPartitionKernel_coeff, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases hx : (0 : LatticeSite d) = x
  · rw [ite_eq_left hx, ← hx]
    exact normalizedPointToPointPartitionFunction_zero_zero hd ν β hExp ω
  · rw [ite_eq_right hx]
    apply normalizedPointToPointPartitionFunction_eq_zero_of_unreachable hd ν β hExp ω 0 x
    intro s
    rw [walkPositionAt_time_zero]
    exact hx

theorem endpointPartitionKernel_support {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    (endpointPartitionKernel hd ν β hExp ω N).coeff.support ⊆
      Finset.univ.image (fun s : WalkSteps d N => walkPositionAt hd s N le_rfl) := by
  classical
  intro x hx
  have hxne := Finsupp.mem_support_iff.mp hx
  rw [endpointPartitionKernel_coeff] at hxne
  by_contra hnot
  apply hxne
  apply normalizedPointToPointPartitionFunction_eq_zero_of_unreachable hd ν β hExp ω N x
  intro t heq
  exact hnot (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, heq⟩)

theorem walkPositionAt_snoc_endpoint {d N : ℕ} (hd : 0 < d) (s : WalkSteps d N)
    (a : Fin d × Bool) :
    walkPositionAt hd (Fin.snoc s a) (N + 1) le_rfl =
      walkPositionAt hd s N le_rfl + stepDisplacement a := by
  rw [walkPositionAt_endpoint_sum, Fin.sum_univ_castSucc, walkPositionAt_endpoint_sum]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem walkPositionAt_one_step {d : ℕ} (hd : 0 < d) (a : Fin d × Bool) :
    walkPositionAt hd (Fin.cons a Fin.elim0) 1 le_rfl = stepDisplacement a := by
  rw [walkPositionAt_endpoint_sum]
  change (∑ k : Fin 1, stepDisplacement ((Fin.cons a Fin.elim0 : WalkSteps d 1) k)) = stepDisplacement a
  rw [Fin.sum_univ_one, Fin.cons_zero]

theorem polymerPathWeight_one_step {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (a : Fin d × Bool) :
    polymerPathWeight hd β ω (Fin.cons a Fin.elim0) =
      Real.exp ((β : ℝ) * ω ((⟨1, by omega⟩ : ℕ+), stepDisplacement a)) := by
  rw [polymerPathWeight_eq_fin]
  change Real.exp ((β : ℝ) * ∑ k : Fin 1,
    ω ((⟨k.val + 1, by omega⟩ : ℕ+),
      walkPositionAt hd (Fin.cons a Fin.elim0) (k.val + 1) (by omega))) = _
  rw [Fin.sum_univ_one]
  change Real.exp ((β : ℝ) * ω ((⟨1, by omega⟩ : ℕ+),
    walkPositionAt hd (Fin.cons a Fin.elim0) 1 le_rfl)) = _
  rw [walkPositionAt_one_step]

theorem polymerPathWeight_snoc {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) (a : Fin d × Bool) :
    polymerPathWeight hd β ω (Fin.snoc s a) =
      polymerPathWeight hd β ω s *
        Real.exp ((β : ℝ) * ω ((⟨N + 1, by omega⟩ : ℕ+),
          walkPositionAt hd s N le_rfl + stepDisplacement a)) := by
  rw [Fin.snoc_eq_append, polymerPathWeight_append, polymerPathWeight_one_step]
  rfl


theorem sum_walkSteps_snoc {d N : ℕ} {A : Type*} [AddCommMonoid A]
    (F : WalkSteps d (N + 1) → A) :
    (∑ s : WalkSteps d (N + 1), F s) =
      ∑ s : WalkSteps d N, ∑ a : Fin d × Bool, F (Fin.snoc s a) := by
  let e : WalkSteps d N × (Fin d × Bool) ≃ WalkSteps d (N + 1) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun s => (Fin.init s, s (Fin.last N))
      left_inv := by
        rintro ⟨s, a⟩
        simp only [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun s => Fin.snoc_init_self s }
  calc
    _ = ∑ p : WalkSteps d N × (Fin d × Bool), F (e p) := (e.sum_comp F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      rfl

theorem normalized_endpoint_step_factor (c lam t w : ℝ) (N : ℕ) :
    Real.exp (-((N + 1 : ℕ) : ℝ) * lam) * (w * Real.exp t) / c ^ (N + 1) =
      Real.exp (t - lam) * (c⁻¹ * (Real.exp (-(N : ℝ) * lam) * w / c ^ N)) := by
  have he : Real.exp (-((N + 1 : ℕ) : ℝ) * lam) * Real.exp t =
      Real.exp (t - lam) * Real.exp (-(N : ℝ) * lam) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = (Real.exp (-((N + 1 : ℕ) : ℝ) * lam) * Real.exp t) * w / (c ^ N * c) := by
      rw [pow_succ]
      ring
    _ = (Real.exp (t - lam) * Real.exp (-(N : ℝ) * lam)) * w / (c ^ N * c) := by rw [he]
    _ = _ := by
      rw [← div_div]
      ring


theorem endpointPartitionKernel_step {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (x : LatticeSite d) :
    (endpointPartitionKernel hd ν β hExp ω (N + 1)).coeff x =
      normalizedDisorderWeight ν β hExp (ω ((⟨N + 1, by omega⟩ : ℕ+), x)) *
        (simpleWalkKernel hd * endpointPartitionKernel hd ν β hExp ω N).coeff x := by
  classical
  rw [endpointPartitionKernel_walk_sum hd ν β hExp ω (N + 1)]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [sum_walkSteps_snoc]
  simp only [walkPositionAt_snoc_endpoint, polymerPathWeight_snoc]
  rw [endpointPartitionKernel_walk_sum hd ν β hExp ω N, simpleWalkKernel_steps hd]
  simp only [Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : walkPositionAt hd t N le_rfl + stepDisplacement a = x
  · have h' : stepDisplacement a + walkPositionAt hd t N le_rfl = x := by
      simpa only [add_comm] using h
    rw [ite_eq_left h, ite_eq_left h', h]
    exact normalized_endpoint_step_factor (2 * (d : ℝ)) (cgf id ν (β : ℝ))
      ((β : ℝ) * ω ((⟨N + 1, by omega⟩ : ℕ+), x)) (polymerPathWeight hd β ω t) N
  · have h' : ¬stepDisplacement a + walkPositionAt hd t N le_rfl = x := by
      intro h'
      apply h
      simpa only [add_comm] using h'
    simp only [ite_eq_right h, ite_eq_right h', mul_zero]


theorem latticeBox_mono {d n N : ℕ} (hn : n ≤ N) : latticeBox d n ⊆ latticeBox d N := by
  intro x hx
  have hcast : (n : ℤ) ≤ (N : ℤ) := by exact_mod_cast hn
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  exact Finset.mem_Icc.mpr ⟨(neg_le_neg hcast).trans hi.1, hi.2.trans hcast⟩

theorem endpointPartitionKernel_support_box {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n N : ℕ) (hn : n ≤ N) :
    (endpointPartitionKernel hd ν β hExp ω n).coeff.support ⊆ latticeBox d N := by
  classical
  intro x hx
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (endpointPartitionKernel_support hd ν β hExp ω n hx)
  exact latticeBox_mono hn (walkPositionAt_mem_latticeBox hd t n le_rfl)

theorem averagedEndpointPartitionKernel_support_box {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n N : ℕ) (hn : n + 1 ≤ N) :
    (simpleWalkKernel hd * endpointPartitionKernel hd ν β hExp ω n).coeff.support ⊆ latticeBox d N := by
  intro x hx
  have hne := Finsupp.mem_support_iff.mp hx
  have hw : (endpointPartitionKernel hd ν β hExp ω (n + 1)).coeff x ≠ 0 := by
    rw [endpointPartitionKernel_step]
    exact mul_ne_zero ((normalizedDisorderWeight_spec ν β hExp).1 _).ne' hne
  exact endpointPartitionKernel_support_box hd ν β hExp ω (n + 1) N hn (Finsupp.mem_support_iff.mpr hw)

theorem endpointPartitionKernel_le_pointMax {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n N : ℕ) (hn : n ≤ N) (x : LatticeSite d) :
    (endpointPartitionKernel hd ν β hExp ω n).coeff x ≤
      normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N := by
  rw [endpointPartitionKernel_coeff]
  exact (normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω N).1.2.2.1 n hn x

theorem averagedEndpointPartitionKernel_le_pointMax {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n N : ℕ) (hn : n ≤ N) (x : LatticeSite d) :
    (simpleWalkKernel hd * endpointPartitionKernel hd ν β hExp ω n).coeff x ≤
      normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N := by
  rw [mul_comm]
  simpa only [simpleWalkKernel_mass, mul_one] using finiteKernel_mul_le_mass
    (endpointPartitionKernel hd ν β hExp ω n) (simpleWalkKernel hd)
    (normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N)
    (endpointPartitionKernel_le_pointMax hd ν β hExp ω n N hn) (simpleWalkKernel_nonneg hd) x

theorem kernelMass_averagedEndpointPartitionKernel {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    kernelMass (simpleWalkKernel hd * endpointPartitionKernel hd ν β hExp ω N) =
      normalizedPartitionFunction hd ν β hExp ω N := by
  rw [map_mul, simpleWalkKernel_mass, one_mul, kernelMass_endpointPartitionKernel]

theorem measurable_polymerPathWeight_throughTime {Ω : Type*} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0 < d) (β : ℝ≥0) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, j.1.val ≤ N → Measurable (ω j)) (s : WalkSteps d N) :
    Measurable (fun z => polymerPathWeight hd β (fun j => ω j z) s) := by
  unfold polymerPathWeight
  exact ((Finset.measurable_sum _ (fun k _ => hm _ (Finset.mem_Icc.mp k.property).2)).const_mul _).exp

theorem measurable_endpointPartitionKernel_coeff_throughTime {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (N : ℕ)
    (hm : ∀ j, j.1.val ≤ N → Measurable (ω j)) (x : LatticeSite d) :
    Measurable (fun z => (endpointPartitionKernel hd ν β hExp (fun j => ω j z) N).coeff x) := by
  classical
  have hf (s : WalkSteps d N) : Measurable (fun z =>
      if walkPositionAt hd s N le_rfl = x then polymerPathWeight hd β (fun j => ω j z) s else (0 : ℝ)) := by
    by_cases hs : walkPositionAt hd s N le_rfl = x
    · simpa only [ite_eq_left hs] using measurable_polymerPathWeight_throughTime hd β ω hm s
    · simpa only [ite_eq_right hs] using (measurable_const : Measurable (fun _ : Ω => (0 : ℝ)))
  have hsum := Finset.measurable_sum Finset.univ (fun s _ => hf s)
  have h := (hsum.div_const ((2 * (d : ℝ)) ^ N)).const_mul (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)))
  simpa only [endpointPartitionKernel_coeff, normalizedPointToPointPartitionFunction,
    pointToPointPartitionFunction] using h

theorem integrable_endpointPartitionKernel_coeff {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ) (x : LatticeSite d) :
    Integrable (fun z => (endpointPartitionKernel hd ν β hExp (fun j => ω j z) N).coeff x) P := by
  simpa only [endpointPartitionKernel_coeff] using
    integrable_normalizedPointToPointPartitionFunction hd ν β hExp P ω hi hLaw N x


end
end LeanPractice.PathOverlap.Internal
