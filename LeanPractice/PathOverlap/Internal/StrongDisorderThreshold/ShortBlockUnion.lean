module

public import LeanPractice.PathOverlap.Internal.FinitePartitionMaxima
import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.EndpointRestartMeasurable
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
The maximum endpoint event through time N is contained in the union of the
point-to-plane events at times 1,...,N when the level is greater than one.
A finite union bound therefore gives a deterministic positive time, with the
loss equal to N. No measurability of an arbitrary realization is assumed.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
namespace LeanPractice.PathOverlap.Internal
public section

theorem exists_measure_ge_div_card_of_finite_union
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (P : Measure Ω) (A : ι → Set Ω) (a : ℝ)
    (h : ENNReal.ofReal a ≤ P (⋃ i, A i)) :
    ∃ i, ENNReal.ofReal (a / (Fintype.card ι : ℝ)) ≤ P (A i) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun j => P (A j)) Finset.univ_nonempty
  have hsum : (∑ j, P (A j)) ≤ (Fintype.card ι : ℝ≥0∞) * P (A i) := by
    simpa only [Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (fun j => P (A j))
        (P (A i)) hi
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨i, ?_⟩
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast]
  apply (ENNReal.div_le_iff' (y := (Fintype.card ι : ℝ≥0∞))
    (by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos))
    (ENNReal.natCast_ne_top (Fintype.card ι))).2
  exact h.trans ((measure_iUnion_fintype_le P A).trans hsum)

theorem normalizedPartitionFunction_time_zero {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (η : ℕ+ × LatticeSite d → ℝ) :
    normalizedPartitionFunction hd ν β hExp η 0 = 1 := by
  simp only [normalizedPartitionFunction, Nat.cast_zero, neg_zero, zero_mul,
    Real.exp_zero, partitionFunction, polymerPathWeight_time_zero,
    pow_zero, div_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, card_walkSteps]

theorem exists_positive_time_tail_of_endpoint_max_tail
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (N : ℕ+) (u a : ℝ) (hu : 1 < u)
    (h : ENNReal.ofReal a ≤ P {z |
      u < normalizedPointToPointPartitionFunctionMax hd ν β hExp
        (fun j => ω j z) N.val}) :
    ∃ s : ℕ+, s.val ≤ N.val ∧
      ENNReal.ofReal (a / (N.val : ℝ)) ≤
        P {z | u < normalizedPartitionFunction hd ν β hExp (fun j => ω j z) s.val} := by
  let A : Fin N.val → Set Ω := fun i =>
    {z | u < normalizedPartitionFunction hd ν β hExp (fun j => ω j z) (i.val + 1)}
  have hsub : {z | u < normalizedPointToPointPartitionFunctionMax hd ν β hExp
      (fun j => ω j z) N.val} ⊆ ⋃ i, A i := by
    intro z hz
    obtain ⟨n, hn, x, hx⟩ :=
      (lt_normalizedPointToPointPartitionFunctionMax_iff hd ν β hExp
        (fun j => ω j z) N.val u).1 hz
    have hp := hx.trans_le (normalizedPointToPointPartitionFunction_le_plane
      hd ν β hExp (fun j => ω j z) n x)
    have hn0 : 0 < n := by
      by_contra hn0
      have heq : n = 0 := Nat.eq_zero_of_not_pos hn0
      rw [heq, normalizedPartitionFunction_time_zero] at hp
      exact (not_lt_of_ge hu.le) hp
    refine mem_iUnion.2 ⟨⟨n - 1, by omega⟩, ?_⟩
    have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hn0
    change u < normalizedPartitionFunction hd ν β hExp (fun j => ω j z) (n - 1 + 1)
    exact hsucc.symm ▸ hp
  have : Nonempty (Fin N.val) := ⟨⟨0, N.property⟩⟩
  obtain ⟨i, hi⟩ := exists_measure_ge_div_card_of_finite_union P A a
    (h.trans (measure_mono hsub))
  refine ⟨⟨i.val + 1, Nat.succ_pos _⟩, Nat.succ_le_of_lt i.isLt, ?_⟩
  simpa only [A, Fintype.card_fin, PNat.mk_coe] using hi

end
end LeanPractice.PathOverlap.Internal
