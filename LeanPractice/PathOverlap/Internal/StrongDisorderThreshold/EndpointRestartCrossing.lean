module

public import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.EndpointRestartAtoms
public import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.EndpointRestartMeasurable
public import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.EndpointRestartIndependence
public import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.EndpointConcatenation
import Mathlib.Tactic

/-! The restart argument at the first crossing in (A.7).

Ordering the countable set of endpoints gives a measurable choice of the
first endpoint at the first crossing time. The calculation uses independent
resampling, reindexing, the finite maximum and deterministic concatenation.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace LeanPractice.PathOverlap.Internal
public section

theorem measure_endpointMax_restart_step {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ j, Measurable (X j))
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (N L : ℕ) :
    P {z | a < normalizedPointToPointPartitionFunctionMax hd ν β hExp
        (fun j => X j z) N} *
      P {z | b < normalizedPointToPointPartitionFunctionMax hd ν β hExp
        (fun j => X j z) L} ≤
      P {z | a * b < normalizedPointToPointPartitionFunctionMax hd ν β hExp
        (fun j => X j z) (N + L)} := by
  classical
  let : Encodable (LatticeSite d) := Encodable.ofCountable (LatticeSite d)
  let e : ℕ → LatticeSite d := fun i => (Encodable.decode i).getD 0
  have he : Function.Surjective e := Encodable.surjective_decode_getD (LatticeSite d) 0
  let F : Ω → ((ℕ+ × LatticeSite d) → ℝ) := fun z j => X j z
  have hF : Measurable F := Measurable.of_eval hm
  let W (η : (ℕ+ × LatticeSite d) → ℝ) (n : ℕ) (x : LatticeSite d) : ℝ :=
    normalizedPointToPointPartitionFunction hd ν β hExp η n x
  let T (r : ℝ) (n : ℕ) : Set (((ℕ+ × LatticeSite d) → ℝ)) :=
    {η | r < normalizedPointToPointPartitionFunctionMax hd ν β hExp η n}
  let C (n i : ℕ) : Set (((ℕ+ × LatticeSite d) → ℝ)) :=
    {η | n ≤ N ∧ a < W η n (e i)}
  let A (n i : ℕ) := endpointRestartAtom C n i
  let B (n i : ℕ) : Set (((ℕ+ × LatticeSite d) → ℝ)) :=
    {η | (η ∘ shiftIndex n (e i)) ∈ T b L}
  let G (q : ℕ × ℕ) : Set Ω := {z | F z ∈ A q.1 q.2 ∩ B q.1 q.2}
  have hWm (n : ℕ) (x : LatticeSite d) :
      Measurable (fun η : (ℕ+ × LatticeSite d) → ℝ => W η n x) :=
    measurable_normalizedPointToPointPartitionFunction hd ν β hExp
      (fun (j : ℕ+ × LatticeSite d) (η : (ℕ+ × LatticeSite d) → ℝ) => η j)
      (fun j => measurable_pi_apply j) n x
  have hTm : MeasurableSet (T b L) :=
    measurableSet_lt_normalizedPointToPointPartitionFunctionMax hd ν β hExp L b
  have hCm (n i : ℕ) : MeasurableSet (C n i) := by
    by_cases hn : n ≤ N
    · simpa only [C, hn, true_and] using measurableSet_lt measurable_const (hWm n (e i))
    · simp only [C, hn, false_and, ofPred_false, MeasurableSet.empty]
  have hAm (n i : ℕ) : MeasurableSet (A n i) :=
    measurableSet_endpointRestartAtom C hCm n i
  have hBm (n i : ℕ) : MeasurableSet (B n i) :=
    hTm.preimage (Measurable.of_eval fun j => measurable_pi_apply (shiftIndex n (e i) j))
  have hAlocal (n i : ℕ) (η ζ : (ℕ+ × LatticeSite d) → ℝ)
      (h : ∀ j, j ∉ {j : ℕ+ × LatticeSite d | n < j.1.val} → η j = ζ j) :
      η ∈ A n i ↔ ζ ∈ A n i := by
    apply endpointRestartAtom_congr_throughTime C C n i η ζ
    intro m hmn r
    have hw : W η m (e r) = W ζ m (e r) :=
      normalizedPointToPointPartitionFunction_congr_before hd ν β hExp m
        (fun j hj => h j (not_lt.mpr (hj.trans hmn))) (e r)
    change (m ≤ N ∧ a < W η m (e r)) ↔ (m ≤ N ∧ a < W ζ m (e r))
    rw [hw]
  have hBlocal (n i : ℕ) (η ζ : (ℕ+ × LatticeSite d) → ℝ)
      (h : ∀ j, j ∈ {j : ℕ+ × LatticeSite d | n < j.1.val} → η j = ζ j) :
      η ∈ B n i ↔ ζ ∈ B n i := by
    have heq : η ∘ shiftIndex n (e i) = ζ ∘ shiftIndex n (e i) := by
      funext j
      exact h _ (by change n < n + j.1.val; exact Nat.lt_add_of_pos_right j.1.property)
    change (η ∘ shiftIndex n (e i) ∈ T b L) ↔ (ζ ∘ shiftIndex n (e i) ∈ T b L)
    rw [heq]
  have hprob (q : ℕ × ℕ) :
      P (G q) = P {z | F z ∈ A q.1 q.2} * P {z | F z ∈ T b L} := by
    have hshift : P {z | F z ∈ B q.1 q.2} = P {z | F z ∈ T b L} :=
      (identDistrib_reindex hm hi hLaw (shiftIndex_injective q.1 (e q.2))).measure_mem_eq hTm
    exact (measure_inter_of_coordinate_locality P X hm hi
      {j : ℕ+ × LatticeSite d | q.1 < j.1.val} (A q.1 q.2) (B q.1 q.2)
      (hAm q.1 q.2) (hBm q.1 q.2) (hAlocal q.1 q.2) (hBlocal q.1 q.2)).trans
        (congrArg (P {z | F z ∈ A q.1 q.2} * ·) hshift)
  have hUnionC : (⋃ n, ⋃ i, C n i) = T a N := by
    ext η
    simp only [mem_iUnion, C, T, mem_ofPred_eq]
    rw [lt_normalizedPointToPointPartitionFunctionMax_iff]
    constructor
    · rintro ⟨n, i, hn, hi⟩
      exact ⟨n, hn, e i, hi⟩
    · rintro ⟨n, hn, x, hx⟩
      obtain ⟨i, rfl⟩ := he x
      exact ⟨n, i, hn, hx⟩
  have hUnionA : (⋃ q : ℕ × ℕ, A q.1 q.2) = T a N := by
    change (⋃ q : ℕ × ℕ, endpointRestartAtom C q.1 q.2) = T a N
    rw [iUnion_prod', iUnion_endpointRestartAtom, hUnionC]
  have hdisjA : Pairwise (fun q r : ℕ × ℕ =>
      Disjoint {z | F z ∈ A q.1 q.2} {z | F z ∈ A r.1 r.2}) := by
    intro q r hqr
    exact (pairwise_disjoint_endpointRestartAtom C hqr).preimage F
  have hmeasureA : P {z | F z ∈ T a N} =
      ∑' q : ℕ × ℕ, P {z | F z ∈ A q.1 q.2} := by
    have heq : (⋃ q : ℕ × ℕ, {z | F z ∈ A q.1 q.2}) = {z | F z ∈ T a N} := by
      change (⋃ q : ℕ × ℕ, F ⁻¹' A q.1 q.2) = F ⁻¹' T a N
      rw [← preimage_iUnion, hUnionA]
    rw [← heq]
    exact measure_iUnion hdisjA (fun q => (hAm q.1 q.2).preimage hF)
  have hdisjG : Pairwise (fun q r : ℕ × ℕ => Disjoint (G q) (G r)) := by
    intro q r hqr
    exact (hdisjA hqr).mono (fun _ h => h.1) (fun _ h => h.1)
  have hmG (q : ℕ × ℕ) : MeasurableSet (G q) :=
    ((hAm q.1 q.2).inter (hBm q.1 q.2)).preimage hF
  have hGsub : (⋃ q, G q) ⊆ {z | F z ∈ T (a * b) (N + L)} := by
    intro z hz
    obtain ⟨⟨n, i⟩, hzi⟩ := mem_iUnion.1 hz
    have hfirst : n ≤ N ∧ a < W (F z) n (e i) := endpointRestartAtom_subset C n i hzi.1
    obtain ⟨m, hmL, y, hy⟩ :=
      (lt_normalizedPointToPointPartitionFunctionMax_iff hd ν β hExp
        (F z ∘ shiftIndex n (e i)) L b).1 hzi.2
    apply (lt_normalizedPointToPointPartitionFunctionMax_iff hd ν β hExp (F z) (N + L) (a * b)).2
    refine ⟨n + m, Nat.add_le_add hfirst.1 hmL, e i + y, ?_⟩
    calc
      a * b ≤ a * W (F z ∘ shiftIndex n (e i)) m y :=
        mul_le_mul_of_nonneg_left hy.le ha
      _ < W (F z) n (e i) * W (F z ∘ shiftIndex n (e i)) m y :=
        mul_lt_mul_of_pos_right hfirst.2 (hb.trans_lt hy)
      _ ≤ _ := normalizedPointToPointPartitionFunction_append_ge hd ν β hExp (F z) (e i) y
  change P {z | F z ∈ T a N} * P {z | F z ∈ T b L} ≤
    P {z | F z ∈ T (a * b) (N + L)}
  calc
    _ = (∑' q : ℕ × ℕ, P {z | F z ∈ A q.1 q.2}) * P {z | F z ∈ T b L} := by rw [hmeasureA]
    _ = ∑' q : ℕ × ℕ, P {z | F z ∈ A q.1 q.2} * P {z | F z ∈ T b L} :=
      ENNReal.tsum_mul_right.symm
    _ = ∑' q : ℕ × ℕ, P (G q) := tsum_congr fun q => (hprob q).symm
    _ = P (⋃ q, G q) := (measure_iUnion hdisjG hmG).symm
    _ ≤ _ := measure_mono hGsub

end
end LeanPractice.PathOverlap.Internal
