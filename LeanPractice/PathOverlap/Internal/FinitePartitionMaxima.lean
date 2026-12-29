module

public import LeanPractice.PathOverlap.PartitionMaxima
public import LeanPractice.PathOverlap.Internal.FinitePartition
public import LeanPractice.PathOverlap.Internal.EndpointPartitionMaxima
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! Integrability and elementary bounds for the two exact finite-horizon maxima. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal
namespace LeanPractice.PathOverlap.Internal
public section
universe u

theorem integrable_of_finite_maximum {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ i, Integrable (f i) P) (hu : ∀ z i, f i z ≤ g z)
    (ha : ∀ z, ∃ i, f i z = g z) : Integrable g P := by
  classical
  have hs : Integrable ((Finset.univ : Finset ι).sup' Finset.univ_nonempty f) P :=
    Finset.sup'_induction Finset.univ_nonempty f (p := fun g : Ω → ℝ => Integrable g P)
      (fun _ hi _ hj => hi.sup hj)
      (fun i _ => hf i)
  have heq : (Finset.univ : Finset ι).sup' Finset.univ_nonempty f = g := by
    funext z
    rw [Finset.sup'_apply]
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun i _ => hu z i)
    · obtain ⟨i, hi⟩ := ha z
      rw [← hi]
      exact Finset.le_sup' (fun j : ι => f j z) (Finset.mem_univ i)
  exact heq ▸ hs

theorem normalizedPartitionFunction_pos {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n : ℕ) :
    0 < normalizedPartitionFunction hd ν β hExp ω n :=
  mul_pos (Real.exp_pos _) (partitionFunction_pos hd β ω n)

theorem integrable_normalizedPartitionFunction {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (n : ℕ) :
    Integrable (fun z => normalizedPartitionFunction hd ν β hExp (fun j => ω j z) n) P := by
  exact (integrable_partitionFunction hd ν P ω hi hLaw n β hExp).const_mul _

theorem integral_normalizedPartitionFunction {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (n : ℕ) :
    (∫ z, normalizedPartitionFunction hd ν β hExp (fun j => ω j z) n ∂P) = 1 := by
  have hm : Real.exp (-(n : ℝ) * cgf id ν (β : ℝ)) * mgf id ν (β : ℝ) ^ n = 1 := by
    rw [← exp_cgf (X := id) hExp, ← Real.exp_nat_mul, ← Real.exp_add]
    have hz : -(n : ℝ) * cgf id ν (β : ℝ) + (n : ℝ) * cgf id ν (β : ℝ) = 0 := by ring
    rw [hz, Real.exp_zero]
  change (∫ z, Real.exp (-(n : ℝ) * cgf id ν (β : ℝ)) *
    partitionFunction hd β (fun j => ω j z) n ∂P) = 1
  rw [integral_const_mul]
  exact (congrArg (fun v : ℝ => Real.exp (-(n : ℝ) * cgf id ν (β : ℝ)) * v)
    (integral_partitionFunction hd ν P ω hi hLaw n β hExp)).trans hm

theorem pointToPointPartitionFunction_le_partitionFunction {d : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ) (n : ℕ) (x : LatticeSite d) :
    pointToPointPartitionFunction hd β ω n x ≤ partitionFunction hd β ω n := by
  unfold pointToPointPartitionFunction partitionFunction
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro s _
  split_ifs
  · exact le_rfl
  · exact (polymerPathWeight_pos hd β ω s).le

theorem normalizedPointToPointPartitionFunction_le_plane {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n : ℕ) (x : LatticeSite d) :
    normalizedPointToPointPartitionFunction hd ν β hExp ω n x ≤
      normalizedPartitionFunction hd ν β hExp ω n :=
  mul_le_mul_of_nonneg_left (pointToPointPartitionFunction_le_partitionFunction hd β ω n x)
    (Real.exp_pos _).le

theorem walkPositionAt_time_zero {d : ℕ} (hd : 0 < d) (s : WalkSteps d 0) :
    walkPositionAt hd s 0 (le_refl 0) = 0 := by
  ext i
  change (∑ j : Fin 0, _) = 0
  exact Finset.sum_eq_zero fun j _ => Fin.elim0 j

theorem polymerPathWeight_time_zero {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d 0) :
    polymerPathWeight hd β ω s = 1 := by
  have : IsEmpty ↥(Finset.Icc (1 : ℕ) 0) := ⟨fun k => by
    have hk := Finset.mem_Icc.mp k.property
    omega⟩
  simp only [polymerPathWeight, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero]

theorem normalizedPointToPointPartitionFunction_zero_zero {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) :
    normalizedPointToPointPartitionFunction hd ν β hExp ω 0 0 = 1 := by
  simp only [normalizedPointToPointPartitionFunction, Nat.cast_zero, neg_zero, zero_mul,
    Real.exp_zero, one_mul, pointToPointPartitionFunction, walkPositionAt_time_zero,
    ite_true, polymerPathWeight_time_zero, pow_zero, div_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_walkSteps, one_mul]

theorem integrable_pointToPointPartitionFunction {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (n : ℕ) (x : LatticeSite d) :
    Integrable (fun z => pointToPointPartitionFunction hd β (fun j => ω j z) n x) P := by
  unfold pointToPointPartitionFunction
  apply Integrable.div_const
  apply integrable_finsetSum
  intro s _
  by_cases hx : walkPositionAt hd s n (le_refl n) = x
  · simpa only [hx, ite_true] using integrable_polymerPathWeight hd ν P ω hi hLaw s β hExp
  · simpa only [hx, ite_false] using (integrable_const (0 : ℝ) : Integrable (fun _ : Ω => (0 : ℝ)) P)

theorem integrable_normalizedPointToPointPartitionFunction {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (n : ℕ) (x : LatticeSite d) :
    Integrable (fun z => normalizedPointToPointPartitionFunction hd ν β hExp
      (fun j => ω j z) n x) P :=
  (integrable_pointToPointPartitionFunction hd ν β hExp P ω hi hLaw n x).const_mul _

theorem normalizedPartitionFunctionMax_nonneg {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    0 ≤ normalizedPartitionFunctionMax hd ν β hExp ω N :=
  (normalizedPartitionFunction_pos hd ν β hExp ω 0).le.trans
    ((normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω N).1.1 0 (Nat.zero_le N))

theorem normalizedPointToPointPartitionFunctionMax_nonneg {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    0 ≤ normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N :=
  (normalizedPointToPointPartitionFunction_nonneg hd ν β hExp ω 0 0).trans
    ((normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω N).1.2.2.1 0 (Nat.zero_le N) 0)

theorem normalizedPointToPointPartitionFunctionMax_le_plane_max {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N ≤
      normalizedPartitionFunctionMax hd ν β hExp ω N := by
  obtain ⟨n, hn, x, heq⟩ := (normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω N).1.2.2.2
  change normalizedPointToPointPartitionFunction hd ν β hExp ω n x =
    normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N at heq
  rw [← heq]
  exact (normalizedPointToPointPartitionFunction_le_plane hd ν β hExp ω n x).trans
    ((normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω N).1.1 n hn)

theorem one_le_normalizedPointToPointPartitionFunctionMax {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    1 ≤ normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N := by
  have h := (normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω N).1.2.2.1
    0 (Nat.zero_le N) 0
  rw [normalizedPointToPointPartitionFunction_zero_zero] at h
  exact h

theorem one_le_normalizedPartitionFunctionMax {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    1 ≤ normalizedPartitionFunctionMax hd ν β hExp ω N :=
  (one_le_normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N).trans
    (normalizedPointToPointPartitionFunctionMax_le_plane_max hd ν β hExp ω N)

theorem normalizedPartitionFunctionMax_le_sum {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    normalizedPartitionFunctionMax hd ν β hExp ω N ≤
      ∑ n : Fin (N + 1), normalizedPartitionFunction hd ν β hExp ω n.val := by
  obtain ⟨n, hn, heq⟩ := (normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω N).1.2.1
  change normalizedPartitionFunction hd ν β hExp ω n =
    normalizedPartitionFunctionMax hd ν β hExp ω N at heq
  rw [← heq]
  exact Finset.single_le_sum (fun j _ => (normalizedPartitionFunction_pos hd ν β hExp ω j.val).le)
    (Finset.mem_univ (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (N + 1)))

theorem integrable_normalizedPartitionFunctionMax {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ) :
    Integrable (fun z => normalizedPartitionFunctionMax hd ν β hExp (fun j => ω j z) N) P := by
  apply integrable_of_finite_maximum P
    (fun (n : Fin (N + 1)) z => normalizedPartitionFunction hd ν β hExp (fun j => ω j z) n.val)
  · intro n
    exact integrable_normalizedPartitionFunction hd ν β hExp P ω hi hLaw n.val
  · intro z n
    exact (normalizedPartitionFunctionMaxima_spec d hd ν β hExp (fun j => ω j z) N).1.1
      n.val (Nat.le_of_lt_succ n.isLt)
  · intro z
    obtain ⟨n, hn, heq⟩ := (normalizedPartitionFunctionMaxima_spec d hd ν β hExp (fun j => ω j z) N).1.2.1
    exact ⟨⟨n, Nat.lt_succ_of_le hn⟩, heq⟩

theorem integrable_normalizedPointToPointPartitionFunctionMax {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ) :
    Integrable (fun z => normalizedPointToPointPartitionFunctionMax hd ν β hExp
      (fun j => ω j z) N) P := by
  classical
  let I := Σ n : Fin (N + 1), WalkSteps d n.val
  let endpoint (q : I) := walkPositionAt hd q.2 q.1.val (le_refl q.1.val)
  let point (q : I) (z : Ω) :=
    normalizedPointToPointPartitionFunction hd ν β hExp (fun j => ω j z) q.1.val (endpoint q)
  have : Nonempty I := ⟨⟨⟨0, Nat.zero_lt_succ N⟩, fun k => Fin.elim0 k⟩⟩
  apply integrable_of_finite_maximum P point
  · intro q
    exact integrable_normalizedPointToPointPartitionFunction hd ν β hExp P ω hi hLaw _ _
  · intro z q
    exact (normalizedPartitionFunctionMaxima_spec d hd ν β hExp (fun j => ω j z) N).1.2.2.1
      q.1.val (Nat.le_of_lt_succ q.1.isLt) (endpoint q)
  · intro z
    obtain ⟨n, hn, x, heq⟩ :=
      (normalizedPartitionFunctionMaxima_spec d hd ν β hExp (fun j => ω j z) N).1.2.2.2
    have hx : ∃ s : WalkSteps d n, walkPositionAt hd s n (le_refl n) = x := by
      by_contra h
      have hz := normalizedPointToPointPartitionFunction_eq_zero_of_unreachable hd ν β hExp
        (fun j => ω j z) n x (by simpa only [not_exists] using h)
      have hzero := normalizedPointToPointPartitionFunction_zero_zero hd ν β hExp (fun j => ω j z)
      have hu := (normalizedPartitionFunctionMaxima_spec d hd ν β hExp (fun j => ω j z) N).1.2.2.1
        0 (Nat.zero_le N) 0
      rw [hzero, ← heq, hz] at hu
      norm_num at hu
    obtain ⟨s, rfl⟩ := hx
    exact ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, s⟩, heq⟩

theorem integral_normalizedPartitionFunctionMax_le {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ) :
    (∫ z, normalizedPartitionFunctionMax hd ν β hExp (fun j => ω j z) N ∂P) ≤ (N : ℝ) + 1 := by
  have hsum : Integrable (fun z => ∑ n : Fin (N + 1),
      normalizedPartitionFunction hd ν β hExp (fun j => ω j z) n.val) P :=
    integrable_finsetSum _ (fun n _ => integrable_normalizedPartitionFunction hd ν β hExp P ω hi hLaw n.val)
  calc
    _ ≤ ∫ z, ∑ n : Fin (N + 1), normalizedPartitionFunction hd ν β hExp (fun j => ω j z) n.val ∂P :=
      integral_mono (integrable_normalizedPartitionFunctionMax hd ν β hExp P ω hi hLaw N) hsum
        (fun z => normalizedPartitionFunctionMax_le_sum hd ν β hExp (fun j => ω j z) N)
    _ = _ := by
      rw [integral_finsetSum _ (fun n _ => integrable_normalizedPartitionFunction hd ν β hExp P ω hi hLaw n.val)]
      simp only [integral_normalizedPartitionFunction hd ν β hExp P ω hi hLaw,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]

theorem integral_normalizedPointToPointPartitionFunctionMax_le {Ω : Type u} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ) :
    (∫ z, normalizedPointToPointPartitionFunctionMax hd ν β hExp
      (fun j => ω j z) N ∂P) ≤ (N : ℝ) + 1 := by
  calc
    _ ≤ ∫ z, normalizedPartitionFunctionMax hd ν β hExp (fun j => ω j z) N ∂P :=
      integral_mono (integrable_normalizedPointToPointPartitionFunctionMax hd ν β hExp P ω hi hLaw N)
        (integrable_normalizedPartitionFunctionMax hd ν β hExp P ω hi hLaw N)
        (fun z => normalizedPointToPointPartitionFunctionMax_le_plane_max hd ν β hExp (fun j => ω j z) N)
    _ ≤ _ := integral_normalizedPartitionFunctionMax_le hd ν β hExp P ω hi hLaw N

end
end LeanPractice.PathOverlap.Internal
