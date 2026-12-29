module

public import LeanPractice.PathOverlap.PolymerModel
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal

universe u

noncomputable section

private abbrev SiteIndex (d : ℕ) := ℕ × LatticeSite d

private theorem card_walkSteps (d N : ℕ) :
    (Fintype.card (WalkSteps d N) : ℝ) = (2 * (d : ℝ)) ^ N := by
  simp [WalkSteps, mul_comm]

private theorem pathWeight_pos {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : SiteIndex d → ℝ) (s : WalkSteps d N) :
    0 < pathWeight hd ν β η s :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

private theorem sum_pathWeight_pos {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (η : SiteIndex d → ℝ) :
    0 < ∑ s : WalkSteps d N, pathWeight hd ν β η s := by
  let : NeZero d := ⟨hd.ne'⟩
  exact Finset.sum_pos (fun s _ => pathWeight_pos hd ν β η s) Finset.univ_nonempty

private theorem normalizedPartition_pos {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (η : SiteIndex d → ℝ) :
    0 < normalizedPartition hd ν β η N := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  exact div_pos (sum_pathWeight_pos hd ν β η) (by positivity)

private theorem normalizedPartition_zero {d : ℕ} (hd : 0 < d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (η : SiteIndex d → ℝ) :
    normalizedPartition hd ν β η 0 = 1 := by
  simp [normalizedPartition, pathWeight, WalkSteps]

private theorem polymerMarginal_bounds {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : SiteIndex d → ℝ) (k : Fin N) (x : LatticeSite d) :
    0 ≤ polymerMarginal hd ν β η k x ∧ polymerMarginal hd ν β η k x ≤ 1 := by
  have hpos := sum_pathWeight_pos (N := N) hd ν β η
  unfold polymerMarginal
  constructor
  · refine div_nonneg (Finset.sum_nonneg fun s _ => ?_) hpos.le
    split_ifs
    · exact (pathWeight_pos hd ν β η s).le
    · rfl
  · refine (div_le_one hpos).2 (Finset.sum_le_sum fun s _ => ?_)
    split_ifs
    · rfl
    · exact (pathWeight_pos hd ν β η s).le

private def layerSites {d N : ℕ} (k : Fin N) : Finset (LatticeSite d) :=
  Finset.univ.image fun s : WalkSteps d N => walkPosition s k

private def sliceOverlap {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : SiteIndex d → ℝ) (k : Fin N) : ℝ :=
  ∑ x ∈ layerSites (d := d) k, (polymerMarginal hd ν β η k x) ^ 2

private theorem measurable_pathWeight {α : Type*} [MeasurableSpace α] {d N : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) {η : SiteIndex d → α → ℝ}
    (hη : ∀ j, Measurable (η j)) (s : WalkSteps d N) :
    Measurable (fun z => pathWeight hd ν β (fun j => η j z) s) := by
  unfold pathWeight
  fun_prop

private theorem measurable_normalizedPartition {α : Type*} [MeasurableSpace α] {d : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) {η : SiteIndex d → α → ℝ}
    (hη : ∀ j, Measurable (η j)) (N : ℕ) :
    Measurable (fun z => normalizedPartition hd ν β (fun j => η j z) N) := by
  unfold normalizedPartition
  exact (Finset.measurable_sum _ fun s _ => measurable_pathWeight hd ν β hη s).div_const _

private theorem measurable_polymerMarginal {α : Type*} [MeasurableSpace α] {d N : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) {η : SiteIndex d → α → ℝ}
    (hη : ∀ j, Measurable (η j)) (k : Fin N) (x : LatticeSite d) :
    Measurable (fun z => polymerMarginal hd ν β (fun j => η j z) k x) := by
  unfold polymerMarginal
  refine (Finset.measurable_sum _ fun s _ => ?_).div
    (Finset.measurable_sum _ fun s _ => measurable_pathWeight hd ν β hη s)
  by_cases hs : walkPosition s k = x
  · simpa only [ite_eq_left hs] using measurable_pathWeight hd ν β hη s
  · simpa only [ite_eq_right hs] using (measurable_const : Measurable (fun _ : α => (0 : ℝ)))

private theorem integrable_sliceOverlap {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) {η : SiteIndex d → α → ℝ}
    (hη : ∀ j, Measurable (η j)) (k : Fin N) :
    Integrable (fun z => sliceOverlap hd ν β (fun j => η j z) k) P := by
  apply integrable_finsetSum
  intro x _
  refine (integrable_const (1 : ℝ)).mono' ((measurable_polymerMarginal hd ν β hη k x).pow_const 2
    |>.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (polymerMarginal_bounds hd ν β (fun j => η j z) k x).1
    (polymerMarginal_bounds hd ν β (fun j => η j z) k x).2

private theorem integrable_log_mean_exp {α ι : Type*} [MeasurableSpace α] {P : Measure α}
    [Fintype ι] [Nonempty ι] {f : ι → α → ℝ}
    (hf : ∀ i, Integrable (f i) P) (hm : ∀ i, Measurable (f i)) :
    Integrable (fun z => Real.log ((∑ i, Real.exp (f i z)) / (Fintype.card ι : ℝ))) P := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  refine (integrable_finsetSum Finset.univ (fun i _ => (hf i).abs)).mono'
    ((Finset.measurable_sum _ (fun i _ => (hm i).exp)).div_const _ |>.log |>.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  let A : ℝ := ∑ i, |f i z|
  have hbound (i : ι) : |f i z| ≤ A :=
    Finset.single_le_sum (fun j _ => abs_nonneg (f j z)) (Finset.mem_univ i)
  have hpos : 0 < (∑ i, Real.exp (f i z)) / (Fintype.card ι : ℝ) :=
    div_pos (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty) hc
  have hsum (b : ℝ) : (∑ _ : ι, b) = (Fintype.card ι : ℝ) * b := by
    simp [nsmul_eq_mul]
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · apply (Real.le_log_iff_exp_le hpos).2
    apply (le_div_iff₀ hc).2
    rw [mul_comm, ← hsum]
    exact Finset.sum_le_sum fun i _ =>
      Real.exp_le_exp.mpr (abs_le.mp (hbound i)).1
  · apply (Real.log_le_iff_le_exp hpos).2
    apply (div_le_iff₀ hc).2
    rw [mul_comm, ← hsum]
    exact Finset.sum_le_sum fun i _ =>
      Real.exp_le_exp.mpr ((le_abs_self (f i z)).trans (hbound i))

private theorem integrable_log_normalizedPartition {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    {η : SiteIndex d → α → ℝ} (hη : ∀ j, Integrable (η j) P)
    (hm : ∀ j, Measurable (η j)) (N : ℕ) :
    Integrable (fun z => Real.log (normalizedPartition hd ν β (fun j => η j z) N)) P := by
  let : NeZero d := ⟨hd.ne'⟩
  let f (s : WalkSteps d N) (z : α) : ℝ :=
    ∑ k : Fin N, (β.val * η (k.val, walkPosition s k) z - cgf id ν β.val)
  have hf (s : WalkSteps d N) : Integrable (f s) P :=
    integrable_finsetSum _ fun k _ => ((hη (k.val, walkPosition s k)).const_mul _).sub
      (integrable_const _)
  have hmf (s : WalkSteps d N) : Measurable (f s) :=
    Finset.measurable_sum _ fun k _ =>
      ((hm (k.val, walkPosition s k)).const_mul _).sub_const _
  simpa only [f, normalizedPartition, pathWeight, card_walkSteps, Real.exp_sum] using
    integrable_log_mean_exp hf hmf

private def siteFactor (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (x : ℝ) : ℝ :=
  Real.exp (β.val * x - cgf id ν β.val)

private def eraseLayer {d : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (k : ℕ) (η : SiteIndex d → ℝ) (j : SiteIndex d) : ℝ :=
  if j.1 = k then cgf id ν β.val / β.val else η j

private theorem siteFactor_erased {d : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (η : SiteIndex d → ℝ) (k : ℕ) (x : LatticeSite d) :
    siteFactor ν β (eraseLayer ν β k η (k, x)) = 1 := by
  simp only [eraseLayer, siteFactor, ite_true]
  rw [mul_div_cancel₀ _ β.property.1.ne', sub_self, Real.exp_zero]

private theorem pathWeight_restore {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : SiteIndex d → ℝ) (k : Fin N) (s : WalkSteps d N) :
    pathWeight hd ν β η s =
      pathWeight hd ν β (eraseLayer ν β k.val η) s *
        siteFactor ν β (η (k.val, walkPosition s k)) := by
  change (∏ j : Fin N, siteFactor ν β (η (j.val, walkPosition s j))) =
    (∏ j : Fin N, siteFactor ν β (eraseLayer ν β k.val η (j.val, walkPosition s j))) * _
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ k),
    ← Finset.prod_erase_mul Finset.univ
      (fun j => siteFactor ν β (eraseLayer ν β k.val η (j.val, walkPosition s j)))
      (Finset.mem_univ k), siteFactor_erased, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjk : j.val ≠ k.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  simp only [eraseLayer, hjk, ite_false]

private theorem sum_by_layer {d N : ℕ} (k : Fin N) (f : WalkSteps d N → ℝ) :
    (∑ x : (layerSites (d := d) k : Set (LatticeSite d)),
      ∑ s : WalkSteps d N, if walkPosition s k = x.val then f s else 0) = ∑ s, f s := by
  let g (x : LatticeSite d) := ∑ s : WalkSteps d N, if walkPosition s k = x then f s else 0
  have hg : (∑ x : (layerSites (d := d) k : Set (LatticeSite d)), g x.val) =
      ∑ x ∈ layerSites (d := d) k, g x := Finset.sum_coe_sort _ g
  change (∑ x : (layerSites (d := d) k : Set (LatticeSite d)), g x.val) = _
  rw [hg]
  simp_rw [g, ← Finset.sum_filter]
  exact Finset.sum_fiberwise_of_maps_to
    (fun s _ => Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩) f

private theorem sum_layer_marginal {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : SiteIndex d → ℝ) (k : Fin N) :
    (∑ x : (layerSites (d := d) k : Set (LatticeSite d)), polymerMarginal hd ν β η k x.val) =
      1 := by
  simp only [polymerMarginal, ← Finset.sum_div, sum_by_layer]
  exact div_self (sum_pathWeight_pos hd ν β η).ne'

private theorem restoration_identities {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (η : SiteIndex d → ℝ) (k : Fin N) :
    let erased := eraseLayer ν β k.val η
    let π := polymerMarginal hd ν β erased k
    let Y (x : LatticeSite d) := siteFactor ν β (η (k.val, x))
    let Z := ∑ x : (layerSites (d := d) k : Set (LatticeSite d)), π x.val * Y x.val
    0 < Z ∧ normalizedPartition hd ν β η N = normalizedPartition hd ν β erased N * Z ∧
      ∀ x, polymerMarginal hd ν β η k x = π x * Y x / Z := by
  intro erased π Y Z
  let total (e : SiteIndex d → ℝ) := ∑ s : WalkSteps d N, pathWeight hd ν β e s
  let fiber (e : SiteIndex d → ℝ) (x : LatticeSite d) :=
    ∑ s : WalkSteps d N, if walkPosition s k = x then pathWeight hd ν β e s else 0
  have hfiber (x : LatticeSite d) : fiber η x = fiber erased x * Y x := by
    dsimp only [fiber]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : walkPosition s k = x
    · simp only [ite_eq_left hs]
      simpa only [Y, hs, erased] using pathWeight_restore hd ν β η k s
    · simp only [ite_eq_right hs, zero_mul]
  have herased : 0 < total erased := sum_pathWeight_pos hd ν β erased
  have htotal : total η = total erased * Z := by
    calc
      total η = ∑ x : (layerSites (d := d) k : Set (LatticeSite d)), fiber η x.val :=
        (sum_by_layer k (pathWeight hd ν β η)).symm
      _ = ∑ x : (layerSites (d := d) k : Set (LatticeSite d)), fiber erased x.val * Y x.val :=
        Finset.sum_congr rfl fun x _ => hfiber x.val
      _ = total erased * Z := by
        dsimp only [Z]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        change fiber erased x.val * Y x.val =
          total erased * (fiber erased x.val / total erased * Y x.val)
        rw [← mul_assoc, mul_div_cancel₀ _ herased.ne']
  have hZ : 0 < Z := by
    have hpos : 0 < total η := sum_pathWeight_pos hd ν β η
    rw [htotal] at hpos
    exact pos_of_mul_pos_right hpos herased.le
  refine ⟨hZ, ?_, fun x => ?_⟩
  · change total η / (2 * (d : ℝ)) ^ N = total erased / (2 * (d : ℝ)) ^ N * Z
    rw [htotal, mul_div_right_comm]
  · change fiber η x / total η = fiber erased x / total erased * Y x / Z
    rw [hfiber, htotal]
    ring

private theorem eraseLayer_idem_of_agree {d : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (k : ℕ) {η η' : SiteIndex d → ℝ}
    (h : ∀ j, j.1 ≠ k → η j = η' j) :
    eraseLayer ν β k η = eraseLayer ν β k η' := by
  funext j
  by_cases hj : j.1 = k
  · simp only [eraseLayer, ite_eq_left hj]
  · simpa only [eraseLayer, ite_eq_right hj] using h j hj

-- Compressing a walk around the deleted time.

private def stepDisplacement {d : ℕ} (a : Fin d × Bool) : LatticeSite d :=
  fun i => if a.1 = i then (if a.2 then (1 : ℤ) else -1) else 0

private theorem walkPosition_insert {d N : ℕ} (k : Fin (N + 1))
    (a : Fin d × Bool) (s : WalkSteps d N) (j : Fin N) :
    walkPosition (k.insertNth a s) (k.succAbove j) =
      walkPosition s j + if k ≤ j.castSucc then stepDisplacement a else 0 := by
  funext i
  simp only [walkPosition, Pi.add_apply]
  rw [Fin.sum_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    Fin.succAbove_le_succAbove_iff]
  have hle : k ≤ k.succAbove j ↔ k ≤ j.castSucc :=
    (lt_iff_le_and_ne.trans (and_iff_left (Fin.succAbove_ne k j).symm)).symm.trans
      (Fin.lt_succAbove_iff_le_castSucc k j)
  simp only [hle]
  by_cases h : k ≤ j.castSucc
  · simp only [h, true_and, ite_true, stepDisplacement, add_comm]
  · simp only [h, false_and, ite_false, Pi.zero_apply, zero_add, add_zero]

/-- After deleting a fixed walk step, shift later times and translate later sites. -/
private def compressedIndex {d : ℕ} (k : ℕ) (a : Fin d × Bool) (j : SiteIndex d) :
    SiteIndex d :=
  if j.1 < k then j else (j.1 + 1, j.2 + stepDisplacement a)

private theorem compressedIndex_injective {d : ℕ} (k : ℕ) (a : Fin d × Bool) :
    Function.Injective (compressedIndex k a) := by
  rintro ⟨t, x⟩ ⟨s, y⟩ h
  by_cases ht : t < k <;> by_cases hs : s < k
  · simpa only [compressedIndex, ite_eq_left ht, ite_eq_left hs] using h
  · have heq : t = s + 1 := congrArg Prod.fst
      (by simpa only [compressedIndex, ite_eq_left ht, ite_eq_right hs] using h :
        (t, x) = (s + 1, y + stepDisplacement a))
    omega
  · have heq : t + 1 = s := congrArg Prod.fst
      (by simpa only [compressedIndex, ite_eq_right ht, ite_eq_left hs] using h :
        (t + 1, x + stepDisplacement a) = (s, y))
    omega
  · have heq : t + 1 = s + 1 ∧ x + stepDisplacement a = y + stepDisplacement a := by
      simpa only [compressedIndex, ite_eq_right ht, ite_eq_right hs, Prod.mk.injEq] using h
    exact Prod.ext (Nat.add_right_cancel heq.1) (add_right_cancel heq.2)

private theorem index_insert {d N : ℕ} (k : Fin (N + 1)) (a : Fin d × Bool)
    (s : WalkSteps d N) (j : Fin N) :
    (((k.succAbove j).val, walkPosition (k.insertNth a s) (k.succAbove j)) : SiteIndex d) =
      compressedIndex k.val a (j.val, walkPosition s j) := by
  rw [walkPosition_insert]
  by_cases h : j.castSucc < k
  · have hval : j.val < k.val := h
    simp only [compressedIndex, hval, ite_true, not_le.mpr h, ite_false,
      Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc, add_zero]
  · have hval : ¬ j.val < k.val := h
    have hle : k ≤ j.castSucc := le_of_not_gt h
    simp only [compressedIndex, hval, ite_false, hle, ite_true,
      Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ]

private theorem pathWeight_compress {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : SiteIndex d → ℝ) (k : Fin (N + 1)) (a : Fin d × Bool) (s : WalkSteps d N) :
    pathWeight hd ν β (eraseLayer ν β k.val η) (k.insertNth a s) =
      pathWeight hd ν β (η ∘ compressedIndex k.val a) s := by
  change (∏ j : Fin (N + 1),
      siteFactor ν β (eraseLayer ν β k.val η (j.val, walkPosition (k.insertNth a s) j))) =
    ∏ j : Fin N, siteFactor ν β (η (compressedIndex k.val a (j.val, walkPosition s j)))
  rw [Fin.prod_univ_succAbove _ k, siteFactor_erased, one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hne : (k.succAbove j).val ≠ k.val := fun h => Fin.succAbove_ne k j (Fin.ext h)
  simp only [eraseLayer, hne, ite_false]
  rw [← index_insert k a s j]

private theorem partition_compress {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : SiteIndex d → ℝ) (k : Fin (N + 1)) :
    normalizedPartition hd ν β (eraseLayer ν β k.val η) (N + 1) =
      (∑ a : Fin d × Bool, normalizedPartition hd ν β (η ∘ compressedIndex k.val a) N) /
        (2 * (d : ℝ)) := by
  let e : (Fin d × Bool) × WalkSteps d N ≃ WalkSteps d (N + 1) :=
    Fin.insertNthEquiv (fun _ => Fin d × Bool) k
  unfold normalizedPartition
  rw [← Equiv.sum_comp e (pathWeight hd ν β (eraseLayer ν β k.val η)), Fintype.sum_prod_type]
  have h (a : Fin d × Bool) (s : WalkSteps d N) :
      pathWeight hd ν β (eraseLayer ν β k.val η) (e (a, s)) =
        pathWeight hd ν β (η ∘ compressedIndex k.val a) s := pathWeight_compress hd ν β η k a s
  simp_rw [h]
  rw [← Finset.sum_div, div_div, pow_succ]

private theorem mean_log_le_log_mean {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    (∑ i, Real.log (f i)) / (Fintype.card ι : ℝ) ≤
      Real.log ((∑ i, f i) / (Fintype.card ι : ℝ)) := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : (∑ _ : ι, (Fintype.card ι : ℝ)⁻¹) = 1 := by
    simp [nsmul_eq_mul, hc.ne']
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (p := f) (fun _ _ => inv_nonneg.mpr hc.le) hw (fun i _ => hf i)
  simpa only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] using hj

private theorem measurable_eraseLayer {α : Type*} [MeasurableSpace α] {d : ℕ}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    {X : SiteIndex d → α → ℝ} (hm : ∀ j, Measurable (X j)) (k : ℕ) (j : SiteIndex d) :
    Measurable (fun z => eraseLayer ν β k (fun i => X i z) j) := by
  by_cases hj : j.1 = k
  · simpa only [eraseLayer, ite_eq_left hj] using
      (measurable_const : Measurable (fun _ : α => cgf id ν β.val / β.val))
  · simpa only [eraseLayer, ite_eq_right hj] using hm j

private theorem integrable_eraseLayer {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {d : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) {X : SiteIndex d → α → ℝ}
    (hi : ∀ j, Integrable (X j) P) (k : ℕ) (j : SiteIndex d) :
    Integrable (fun z => eraseLayer ν β k (fun i => X i z) j) P := by
  by_cases hj : j.1 = k
  · simpa only [eraseLayer, ite_eq_left hj] using
      (integrable_const (μ := P) (cgf id ν β.val / β.val))
  · simpa only [eraseLayer, ite_eq_right hj] using hi j

/-- An injective relabelling preserves the law of a field of iid coordinates. -/
private theorem identDistrib_reindex {α J : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {X : J → α → ℝ}
    (hm : ∀ j, Measurable (X j)) (hind : iIndepFun X P)
    (hLaw : ∀ j, IdentDistrib (X j) id P ν) {f : J → J} (hf : Function.Injective f) :
    IdentDistrib (fun z j => X (f j) z) (fun z j => X j z) P P := by
  refine ⟨(Measurable.of_eval fun j => hm (f j)).aemeasurable,
    (Measurable.of_eval hm).aemeasurable, ?_⟩
  have hMap (j : J) : P.map (X j) = ν := by
    rw [(hLaw j).map_eq, Measure.map_id]
  rw [(hind.precomp hf).map_fun_eq_infinitePi_map (fun j => hm (f j)),
    hind.map_fun_eq_infinitePi_map hm]
  simp only [hMap]

private theorem expected_log_compression {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    {X : SiteIndex d → α → ℝ} (hm : ∀ j, Measurable (X j)) (hi : ∀ j, Integrable (X j) P)
    (hind : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν) (k : Fin (N + 1)) :
    (∫ z, Real.log (normalizedPartition hd ν β (fun j => X j z) N) ∂P) ≤
      ∫ z, Real.log (normalizedPartition hd ν β
        (eraseLayer ν β k.val (fun j => X j z)) (N + 1)) ∂P := by
  let : NeZero d := ⟨hd.ne'⟩
  let L (z : α) := Real.log (normalizedPartition hd ν β (fun j => X j z) N)
  let D (a : Fin d × Bool) (z : α) :=
    Real.log (normalizedPartition hd ν β (fun j => X (compressedIndex k.val a j) z) N)
  let E (z : α) := Real.log
    (normalizedPartition hd ν β (eraseLayer ν β k.val (fun j => X j z)) (N + 1))
  have hD (a : Fin d × Bool) : Integrable (D a) P :=
    integrable_log_normalizedPartition hd ν β (fun j => hi (compressedIndex k.val a j))
      (fun j => hm (compressedIndex k.val a j)) N
  have hE : Integrable E P :=
    integrable_log_normalizedPartition hd ν β (integrable_eraseLayer ν β hi k.val)
      (measurable_eraseLayer ν β hm k.val) (N + 1)
  have hCard : (Fintype.card (Fin d × Bool) : ℝ) = 2 * (d : ℝ) := by
    simp [mul_comm]
  have hG : Measurable (fun e : SiteIndex d → ℝ => Real.log (normalizedPartition hd ν β e N)) :=
    (measurable_normalizedPartition hd ν β (η := fun j (e : SiteIndex d → ℝ) => e j)
      measurable_pi_apply N).log
  have hDlaw (a : Fin d × Bool) : (∫ z, D a z ∂P) = ∫ z, L z ∂P :=
    ((identDistrib_reindex hm hind hLaw (compressedIndex_injective k.val a)).comp
      hG).integral_eq
  have hj (z : α) : (∑ a : Fin d × Bool, D a z) / (2 * (d : ℝ)) ≤ E z := by
    dsimp only [E]
    rw [partition_compress]
    simpa only [D, hCard, Function.comp_def] using mean_log_le_log_mean
      (fun a : Fin d × Bool =>
        normalizedPartition_pos (N := N) hd ν β (fun j => X (compressedIndex k.val a j) z))
  change (∫ z, L z ∂P) ≤ ∫ z, E z ∂P
  calc
    (∫ z, L z ∂P) = (∑ a : Fin d × Bool, ∫ z, D a z ∂P) / (2 * (d : ℝ)) := by
      simp only [hDlaw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard]
      rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]
    _ = ∫ z, (∑ a : Fin d × Bool, D a z) / (2 * (d : ℝ)) ∂P := by
      rw [integral_div, integral_finsetSum _ (fun a _ => hD a)]
    _ ≤ ∫ z, E z ∂P :=
      integral_mono ((integrable_finsetSum _ fun a _ => hD a).div_const _) hE hj

private theorem weighted_sum_log_defect_fintype
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
    (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν)) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (β : ℝ), β ∈ Icc βmin βmax →
      ∀ (ι : Type) [Fintype ι] (π : ι → ℝ), (∀ i, 0 ≤ π i) → (∑ i, π i) = 1 →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : ι → Ω → ℝ), iIndepFun Y P →
        (∀ i, IdentDistrib (Y i) (fun x => Real.exp (β * x - cgf id ν β)) P ν) →
        let Z : Ω → ℝ := fun z => ∑ i, π i * Y i z;
        -(∫ z, Real.log (Z z) ∂P) ≤
          ε + B * (∫ z, (∑ i, (π i * Y i z / Z z) ^ 2) ∂P) := by
  obtain ⟨B, hB, h⟩ :=
    weighted_sum_log_defect.{u} ν hmean hsecond hexp βmin βmax hmin hmax hI ε hε
  refine ⟨B, hB, ?_⟩
  intro β hβ ι inst π hπ₀ hπ Ω mΩ P hP Y hind hLaw
  let e := (Fintype.equivFin ι).symm
  have hπ' : (∑ j : Fin (Fintype.card ι), π (e j)) = 1 := (e.sum_comp π).trans hπ
  have hZ (z : Ω) :
      (∑ j : Fin (Fintype.card ι), π (e j) * Y (e j) z) = ∑ i, π i * Y i z :=
    e.sum_comp (fun i => π i * Y i z)
  have hr := (h β hβ (Fintype.card ι) (fun j => π (e j)) (fun j => hπ₀ (e j)) hπ'
    Ω P (fun j => Y (e j)) (hind.precomp e.injective) (fun j => hLaw (e j))).2
  dsimp only at hr ⊢
  simp_rw [hZ] at hr
  convert hr using 3
  apply integral_congr_ae
  exact Eventually.of_forall fun z =>
    (e.sum_comp (fun i => (π i * Y i z / (∑ j, π j * Y j z)) ^ 2)).symm

/-- Resample the coordinates in a set using a second copy of the disorder. -/
private def refresh {α J : Type*} (S : Set J) (X : J → α → ℝ) (j : J) (w : α × α) : ℝ :=
  if j ∈ S then X j w.2 else X j w.1

private theorem measurable_refresh {α J : Type*} [MeasurableSpace α] (S : Set J)
    {X : J → α → ℝ} (hm : ∀ j, Measurable (X j)) (j : J) :
    Measurable (refresh S X j) := by
  change Measurable (fun w => refresh S X j w)
  by_cases hj : j ∈ S
  · simpa only [refresh, ite_eq_left hj, Function.comp_def] using (hm j).comp measurable_snd
  · simpa only [refresh, ite_eq_right hj, Function.comp_def] using (hm j).comp measurable_fst

private theorem integrable_refresh {α J : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] (S : Set J)
    {X : J → α → ℝ} (hi : ∀ j, Integrable (X j) P) (j : J) :
    Integrable (refresh S X j) (P.prod P) := by
  change Integrable (fun w => refresh S X j w) (P.prod P)
  by_cases hj : j ∈ S
  · simpa only [refresh, ite_eq_left hj, Function.comp_def] using
      (measurePreserving_snd (μ := P) (ν := P)).integrable_comp (hi j).aestronglyMeasurable
        |>.2 (hi j)
  · simpa only [refresh, ite_eq_right hj, Function.comp_def] using
      (measurePreserving_fst (μ := P) (ν := P)).integrable_comp (hi j).aestronglyMeasurable
        |>.2 (hi j)

private theorem identDistrib_refresh {α J : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] (S : Set J) {X : J → α → ℝ} (hm : ∀ j, Measurable (X j))
    (hind : iIndepFun X P) :
    IdentDistrib (fun z j => X j z) (fun w j => refresh S X j w) P (P.prod P) := by
  let F (z : α) (j : (Sᶜ : Set J)) := X j.val z
  let G (z : α) (j : S) := X j.val z
  have hF : Measurable F := Measurable.of_eval fun j => hm j.val
  have hG : Measurable G := Measurable.of_eval fun j => hm j.val
  have hind' : IndepFun F G P := hind.indepFun_set _ _ disjoint_compl_left hm
  have hV : Measurable (Prod.map F G) :=
    (hF.comp measurable_fst).prodMk (hG.comp measurable_snd)
  have hDist : IdentDistrib (fun z => (F z, G z)) (Prod.map F G) P (P.prod P) :=
    ⟨(hF.prodMk hG).aemeasurable, hV.aemeasurable,
      (hind'.map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).trans
        (Measure.map_prod_map P P hF hG)⟩
  let join (w : ((Sᶜ : Set J) → ℝ) × (S → ℝ)) (j : J) :=
    if h : j ∈ S then w.2 ⟨j, h⟩ else w.1 ⟨j, h⟩
  have hJoin : Measurable join := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ S
    · simpa only [join, dite_eq_left hj, Function.comp_def] using
        (measurable_pi_apply (⟨j, hj⟩ : S)).comp
          (measurable_snd : Measurable (Prod.snd : ((Sᶜ : Set J) → ℝ) × (S → ℝ) → S → ℝ))
    · simpa only [join, dite_eq_right hj, Function.comp_def] using
        (measurable_pi_apply (⟨j, hj⟩ : (Sᶜ : Set J))).comp
          (measurable_fst : Measurable (Prod.fst : ((Sᶜ : Set J) → ℝ) × (S → ℝ) → (Sᶜ : Set J) → ℝ))
  have h1 : join ∘ (fun z => (F z, G z)) = (fun z j => X j z) := by
    funext z j
    by_cases hj : j ∈ S <;> simp [join, hj, F, G]
  have h2 : join ∘ Prod.map F G = (fun w j => refresh S X j w) := by
    funext w j
    by_cases hj : j ∈ S <;> simp [join, refresh, hj, F, G]
  rw [← h1, ← h2]
  exact hDist.comp hJoin

private theorem sliceOverlap_as_sum {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (η : SiteIndex d → ℝ) (k : Fin N) :
    sliceOverlap hd ν β η k = ∑ x : (layerSites (d := d) k : Set (LatticeSite d)),
      (polymerMarginal hd ν β η k x.val) ^ 2 := by
  exact (Finset.sum_coe_sort _ (fun x => (polymerMarginal hd ν β η k x) ^ 2)).symm

-- Restore the deleted layer using an independent disorder sample.

private theorem expected_log_restoration {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    {X : SiteIndex d → α → ℝ} (hm : ∀ j, Measurable (X j)) (hi : ∀ j, Integrable (X j) P)
    (hind : iIndepFun X P) (k : Fin N) (ε B : ℝ)
    (hDefect : ∀ (π : (layerSites (d := d) k : Set (LatticeSite d)) → ℝ),
      (∀ i, 0 ≤ π i) → (∑ i, π i) = 1 →
      let Y := fun (i : (layerSites (d := d) k : Set (LatticeSite d))) z =>
        siteFactor ν β (X (k.val, i.val) z)
      let Z := fun z => ∑ i, π i * Y i z;
      -(∫ z, Real.log (Z z) ∂P) ≤
        ε + B * (∫ z, (∑ i, (π i * Y i z / Z z) ^ 2) ∂P)) :
    (∫ z, Real.log (normalizedPartition hd ν β (eraseLayer ν β k.val (fun j => X j z)) N) ∂P) -
      (∫ z, Real.log (normalizedPartition hd ν β (fun j => X j z) N) ∂P) ≤
      ε + B * (∫ z, sliceOverlap hd ν β (fun j => X j z) k ∂P) := by
  let S : Set (SiteIndex d) := {j | j.1 = k.val}
  let Xr : SiteIndex d → α × α → ℝ := refresh S X
  let E (z : α) := eraseLayer ν β k.val (fun j => X j z)
  let A (z : α) := Real.log (normalizedPartition hd ν β (E z) N)
  let L (w : α × α) := Real.log (normalizedPartition hd ν β (fun j => Xr j w) N)
  let O (w : α × α) := sliceOverlap hd ν β (fun j => Xr j w) k
  let D (w : α × α) := A w.1 - L w
  have hA : Integrable A P :=
    integrable_log_normalizedPartition hd ν β (integrable_eraseLayer ν β hi k.val)
      (measurable_eraseLayer ν β hm k.val) N
  have hA' : Integrable (fun w : α × α => A w.1) (P.prod P) :=
    ((measurePreserving_fst (μ := P) (ν := P)).integrable_comp hA.aestronglyMeasurable).2 hA
  have hL : Integrable L (P.prod P) :=
    integrable_log_normalizedPartition hd ν β (integrable_refresh S hi)
      (measurable_refresh S hm) N
  have hO : Integrable O (P.prod P) := integrable_sliceOverlap hd ν β (measurable_refresh S hm) k
  have hD : Integrable D (P.prod P) := hA'.sub hL
  have hDist := identDistrib_refresh S hm hind
  have hmL : Measurable (fun e : SiteIndex d → ℝ => Real.log (normalizedPartition hd ν β e N)) :=
    (measurable_normalizedPartition hd ν β
      (η := fun j (e : SiteIndex d → ℝ) => e j) measurable_pi_apply N).log
  have hmO : Measurable (fun e : SiteIndex d → ℝ => sliceOverlap hd ν β e k) := by
    unfold sliceOverlap
    exact Finset.measurable_sum _ fun x _ =>
      (measurable_polymerMarginal hd ν β (η := fun j (e : SiteIndex d → ℝ) => e j)
        measurable_pi_apply k x).pow_const 2
  have hLI : (∫ z, Real.log (normalizedPartition hd ν β (fun j => X j z) N) ∂P) =
      ∫ w, L w ∂(P.prod P) := (hDist.comp hmL).integral_eq
  have hOI : (∫ z, sliceOverlap hd ν β (fun j => X j z) k ∂P) =
      ∫ w, O w ∂(P.prod P) := (hDist.comp hmO).integral_eq
  have hDI : (∫ w, D w ∂(P.prod P)) = (∫ z, A z ∂P) - ∫ w, L w ∂(P.prod P) := by
    dsimp only [D]
    rw [integral_sub hA' hL, integral_fun_fst]
    simp

  -- Fix the retained disorder before applying the estimate to the refreshed layer.
  have hInner (z : α) :
      (∫ z', D (z, z') ∂P) ≤ ε + B * (∫ z', O (z, z') ∂P) := by
    let ι := (layerSites (d := d) k : Set (LatticeSite d))
    let π (i : ι) := polymerMarginal hd ν β (E z) k i.val
    let Y (i : ι) (z' : α) := siteFactor ν β (X (k.val, i.val) z')
    let Z (z' : α) := ∑ i : ι, π i * Y i z'
    have hR (z' : α) :
        0 < Z z' ∧
          normalizedPartition hd ν β (fun j => Xr j (z, z')) N =
            normalizedPartition hd ν β (E z) N * Z z' ∧
          ∀ i : ι, polymerMarginal hd ν β (fun j => Xr j (z, z')) k i.val =
            π i * Y i z' / Z z' := by
      let η : SiteIndex d → ℝ := fun j => Xr j (z, z')
      have he : eraseLayer ν β k.val η = E z := by
        apply eraseLayer_idem_of_agree
        intro j hj
        simp only [η, Xr, refresh, S, Set.mem_ofPred_eq, ite_eq_right hj]
      have hf (x : LatticeSite d) : η (k.val, x) = X (k.val, x) z' := by
        simp only [η, Xr, refresh, S, Set.mem_ofPred_eq, ite_true]
      obtain ⟨hZ, hW, hQ⟩ := restoration_identities hd ν β η k
      dsimp only at hZ hW hQ
      simp_rw [he, hf] at hZ hW hQ
      exact ⟨hZ, hW, fun i => hQ i.val⟩
    have hlog (z' : α) : D (z, z') = -Real.log (Z z') := by
      dsimp only [D, A, L]
      rw [(hR z').2.1, Real.log_mul (normalizedPartition_pos hd ν β (E z)).ne'
        (hR z').1.ne']
      ring
    have hoverlap (z' : α) : O (z, z') = ∑ i : ι, (π i * Y i z' / Z z') ^ 2 := by
      dsimp only [O]
      rw [sliceOverlap_as_sum]
      exact Finset.sum_congr rfl fun i _ => congrArg (fun r : ℝ => r ^ 2) ((hR z').2.2 i)
    have hr := hDefect π
      (fun i => (polymerMarginal_bounds hd ν β (E z) k i.val).1)
      (sum_layer_marginal hd ν β (E z) k)
    simpa only [hlog, hoverlap, integral_neg] using hr

  have hProd : (∫ w, D w ∂(P.prod P)) ≤ ε + B * (∫ w, O w ∂(P.prod P)) := by
    rw [integral_prod _ hD, integral_prod _ hO]
    calc
      (∫ z, ∫ z', D (z, z') ∂P ∂P) ≤
          ∫ z, ε + B * (∫ z', O (z, z') ∂P) ∂P :=
        integral_mono hD.integral_prod_left
          ((integrable_const ε).add (hO.integral_prod_left.const_mul B)) hInner
      _ = _ := by
        rw [integral_add (integrable_const ε) (hO.integral_prod_left.const_mul B),
          integral_const_mul, integral_const]
        simp
  rw [hLI, hOI, ← hDI]
  exact hProd

private theorem integrable_disorder_id (ν : Measure ℝ)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    Integrable (id : ℝ → ℝ) ν := by
  obtain ⟨a, ha, hExp⟩ := hexp
  refine (hExp.const_mul a⁻¹).mono' measurable_id.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  change ‖x‖ ≤ a⁻¹ * Real.exp (a * |x|)
  rw [Real.norm_eq_abs, inv_mul_eq_div, le_div_iff₀ ha, mul_comm |x| a]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

private theorem average_increment {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    {X : SiteIndex d → α → ℝ} (hm : ∀ j, Measurable (X j))
    (ε B : ℝ) (c : ℝ)
    (h : ∀ k : Fin (N + 1),
      c ≤ ε + B * (∫ z, sliceOverlap hd ν β (fun j => X j z) k ∂P)) :
    c ≤ ε + B * (∫ z, fullPathOverlap hd ν β (fun j => X j z) (N + 1) N.zero_lt_succ ∂P) := by
  let s (k : Fin (N + 1)) := ∫ z, sliceOverlap hd ν β (fun j => X j z) k ∂P
  have hInt :
      (∫ z, fullPathOverlap hd ν β (fun j => X j z) (N + 1) N.zero_lt_succ ∂P) =
        (∑ k, s k) / ((N + 1 : ℕ) : ℝ) := by
    change (∫ z, ((∑ k : Fin (N + 1), sliceOverlap hd ν β (fun j => X j z) k) /
      ((N + 1 : ℕ) : ℝ)) ∂P) = _
    rw [integral_div, integral_finsetSum _ (fun k _ => integrable_sliceOverlap hd ν β hm k)]
  have havg := Finset.sum_le_sum (s := Finset.univ) (fun k _ => h k)
  have hc : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  rw [hInt]
  apply (mul_le_mul_iff_right₀ hc).1
  have hs : ((N + 1 : ℕ) : ℝ) * c ≤
      ((N + 1 : ℕ) : ℝ) * ε + B * (∑ k, s k) := by
    simpa only [s, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using havg
  rw [mul_add, mul_left_comm _ B, mul_div_cancel₀ _ hc.ne']
  exact hs

set_option linter.unusedVariables false in
public theorem free_energy_le_overlap_average :
    ∀ (d : ℕ) (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0)
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
    (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν))
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (ε : ℝ) (hε : 0 < ε),
    ∃ B : ℝ, 0 < B ∧
      ∀ (β : ℝ) (hβ : β ∈ Icc βmin βmax),
      let temp : AdmissibleTemperature ν :=
        ⟨β, lt_of_lt_of_le hmin hβ.1, interior_subset (hI hβ)⟩
      ∀ (N : ℕ), 0 < N →
        -finiteFreeEnergy hd ν P ω hexp hLaw N temp ≤ ε +
          (B / (N : ℝ)) *
            ∑ i : Fin N, ∫ z,
              fullPathOverlap hd ν temp (fun j => ω j z) (i.val + 1)
                (Nat.zero_lt_succ i.val) ∂P := by
  intro d hd ν hν hmean hsecond hexp βmin βmax hmin hmax hI Ω mΩ P hP ω hIndep hLaw ε hε
  obtain ⟨B, hB, hDefect⟩ :=
    weighted_sum_log_defect_fintype.{u} ν hmean hsecond hexp βmin βmax hmin hmax hI ε hε
  refine ⟨B, hB, ?_⟩
  intro β hβ temp N hN
  -- Replace each coordinate by a measurable version. The index set is countable.
  let X (j : SiteIndex d) := (hLaw j).aemeasurable_fst.mk (ω j)
  have hm (j : SiteIndex d) : Measurable (X j) := (hLaw j).aemeasurable_fst.measurable_mk
  have hae (j : SiteIndex d) : ω j =ᵐ[P] X j := (hLaw j).aemeasurable_fst.ae_eq_mk
  have hX : ∀ᵐ z ∂P, (fun j => ω j z) = (fun j => X j z) :=
    (ae_all_iff.2 hae).mono fun _ hz => funext hz
  have hXi : iIndepFun X P := iIndepFun.congr hae hIndep
  have hXL (j : SiteIndex d) : IdentDistrib (X j) id P ν :=
    (IdentDistrib.of_ae_eq (hLaw j).aemeasurable_fst (hae j)).symm.trans (hLaw j)
  have hInt (j : SiteIndex d) : Integrable (X j) P :=
    (hXL j).integrable_iff.2 (integrable_disorder_id ν hexp)
  let L (n : ℕ) := ∫ z, Real.log (normalizedPartition hd ν temp (fun j => X j z) n) ∂P
  let R (n : ℕ) := ∫ z, fullPathOverlap hd ν temp (fun j => X j z) (n + 1) n.zero_lt_succ ∂P
  have hStep (n : ℕ) : L n - L (n + 1) ≤ ε + B * R n := by
    apply average_increment hd ν temp hm
    intro k
    have hcomp := expected_log_compression hd ν temp hm hInt hXi hXL k
    refine (sub_le_sub_right hcomp (L (n + 1))).trans
      (expected_log_restoration hd ν temp hm hInt hXi k ε B ?_)
    intro π hπ₀ hπ
    let ι := (layerSites (d := d) k : Set (LatticeSite d))
    let f (i : ι) : SiteIndex d := (k.val, i.val)
    have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg Prod.snd he)
    have hsite : Measurable (siteFactor ν temp) := by unfold siteFactor; fun_prop
    have hi : iIndepFun (fun (i : ι) z => siteFactor ν temp (X (f i) z)) P :=
      (hXi.precomp hf).comp (fun _ => siteFactor ν temp) (fun _ => hsite)
    have hl (i : ι) :
        IdentDistrib (fun z => siteFactor ν temp (X (f i) z)) (siteFactor ν temp) P ν :=
      (hXL (f i)).comp hsite
    exact hDefect β hβ ι π hπ₀ hπ Ω P _ hi hl
  have hSum (n : ℕ) : -L n ≤ (n : ℝ) * ε + B * ∑ i : Fin n, R i.val := by
    induction n with
    | zero =>
      have h0 : L 0 = 0 := by simp [L, normalizedPartition_zero]
      simp [h0]
    | succ n ih =>
      calc
        -L (n + 1) = -L n + (L n - L (n + 1)) := by ring
        _ ≤ ((n : ℝ) * ε + B * ∑ i : Fin n, R i.val) + (ε + B * R n) :=
          add_le_add ih (hStep n)
        _ = _ := by
          rw [Fin.sum_univ_castSucc]
          simp only [Nat.cast_succ, Fin.val_castSucc, Fin.val_last]
          ring
  have hL :
      (∫ z, Real.log (normalizedPartition hd ν temp (fun j => ω j z) N) ∂P) = L N :=
    integral_congr_ae (hX.mono fun _ hz => congrArg (fun e =>
      Real.log (normalizedPartition hd ν temp e N)) hz)
  have hR (n : ℕ) :
      (∫ z, fullPathOverlap hd ν temp (fun j => ω j z) (n + 1) n.zero_lt_succ ∂P) = R n :=
    integral_congr_ae (hX.mono fun _ hz => congrArg (fun e =>
      fullPathOverlap hd ν temp e (n + 1) n.zero_lt_succ) hz)
  rw [finiteFreeEnergy, ite_eq_right hN.ne', hL, ← neg_div]
  simp_rw [hR]
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    -L N / (N : ℝ) ≤ ((N : ℝ) * ε + B * ∑ i : Fin N, R i.val) / (N : ℝ) :=
      div_le_div_of_nonneg_right (hSum N) hN'.le
    _ = _ := by field_simp

end
end LeanPractice.PathOverlap.Internal
