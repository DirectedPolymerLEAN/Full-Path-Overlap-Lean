module

public import LeanPractice.PathOverlap.Internal.ClippedRows
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-! The joint law of the finitely many complete disorder layers used by a horizon. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal

@[expose] public section

def finiteRows {Ω : Type*} {d N : ℕ} (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (z : Ω) (i : Fin N) (x : LatticeSite d) : ℝ :=
  X ((⟨i.val + 1, Nat.zero_lt_succ _⟩ : ℕ+), x) z

theorem measurable_finiteRows {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    {X : (ℕ+ × LatticeSite d) → Ω → ℝ} (hm : ∀ j, Measurable (X j)) :
    Measurable (finiteRows (N := N) X) :=
  Measurable.of_eval fun i => Measurable.of_eval fun x =>
    hm ((⟨i.val + 1, Nat.zero_lt_succ _⟩ : ℕ+), x)

theorem map_finiteRows {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ j, Measurable (X j))
    (hi : iIndepFun X P) (hl : ∀ j, IdentDistrib (X j) id P ν) :
    P.map (finiteRows (N := N) X) =
      Measure.pi (fun _ : Fin N => Measure.infinitePi (fun _ : LatticeSite d => ν)) := by
  let f (p : Fin N × LatticeSite d) : ℕ+ × LatticeSite d :=
    ((⟨p.1.val + 1, Nat.zero_lt_succ _⟩ : ℕ+), p.2)
  have hf : Function.Injective f := by
    intro p q h
    apply Prod.ext
    · apply Fin.ext
      exact Nat.add_right_cancel (congrArg (fun j : ℕ+ × LatticeSite d => j.1.val) h)
    · exact congrArg (fun j : ℕ+ × LatticeSite d => j.2) h
  let Y (p : Fin N × LatticeSite d) (z : Ω) := X (f p) z
  have hYm (p : Fin N × LatticeSite d) : Measurable (Y p) := hm (f p)
  have hYi : iIndepFun Y P := hi.precomp hf
  have hYl (p : Fin N × LatticeSite d) : P.map (Y p) = ν := by
    rw [(hl (f p)).map_eq, Measure.map_id]
  have hYmap : P.map (fun z p => Y p z) =
      Measure.infinitePi (fun _ : Fin N × LatticeSite d => ν) := by
    simpa only [hYl] using hYi.map_fun_eq_infinitePi_map hYm
  let E := MeasurableEquiv.curry (Fin N) (LatticeSite d) ℝ
  have heq : finiteRows (N := N) X = E ∘ (fun z p => Y p z) := rfl
  rw [heq, ← Measure.map_map E.measurable (Measurable.of_eval hYm), hYmap,
    Measure.infinitePi_map_curry (fun _ _ => ν), Measure.infinitePi_eq_pi]

theorem rowEnvironment_finiteRows {Ω : Type*} {d N : ℕ}
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (z : Ω)
    (j : ℕ+ × LatticeSite d) (hj : j.1.val ≤ N) :
    rowEnvironment (finiteRows (N := N) X z) j = X j z := by
  unfold rowEnvironment
  split
  · unfold finiteRows
    apply congrArg (fun r => X r z)
    apply Prod.ext
    · apply Subtype.ext
      exact Nat.sub_add_cancel j.1.property
    · rfl
  · rename_i h
    exact False.elim (h hj)

theorem hasSubgaussianMGF_clipped_log_partition {Ω : Type*} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0 < d) (β : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hl : ∀ j, IdentDistrib (X j) id P ν) (T : ℝ≥0) :
    let L (z : Ω) := Real.log
      (partitionFunction hd β (fun j => clampDisorder T (X j z)) N)
    HasSubgaussianMGF (fun z => L z - ∫ w, L w ∂P)
      ((N : ℝ≥0) * (2 * β * T) ^ 2) P := by
  intro L
  let μ := Measure.pi
    (fun _ : Fin N => Measure.infinitePi (fun _ : LatticeSite d => ν))
  let F (U : Fin N → LatticeSite d → ℝ) := Real.log
    (partitionFunction hd β (fun j => clampDisorder T (rowEnvironment U j)) N)
  have hmF : Measurable F :=
    (measurable_partitionFunction hd β
      (fun j => (measurable_clampDisorder T).comp (measurable_rowEnvironment j)) N).log
  have hMap : P.map (finiteRows (N := N) X) = μ := map_finiteRows ν P X hm hi hl
  have hEq (z : Ω) : F (finiteRows (N := N) X z) = L z := by
    apply congrArg Real.log
    apply partitionFunction_congr_before hd β N
    intro j hj
    exact congrArg (clampDisorder T) (rowEnvironment_finiteRows X z j hj)
  have hDist : IdentDistrib (finiteRows (N := N) X) id P μ :=
    ⟨(measurable_finiteRows hm).aemeasurable, measurable_id.aemeasurable,
      hMap.trans Measure.map_id.symm⟩
  have hE : (∫ z, L z ∂P) = ∫ U, F U ∂μ := by
    calc
      _ = ∫ z, F (finiteRows (N := N) X z) ∂P :=
        integral_congr_ae (Eventually.of_forall fun z => (hEq z).symm)
      _ = _ := (hDist.comp hmF).integral_eq
  have hSG : HasSubgaussianMGF (fun U => F U - ∫ V, F V ∂μ)
      ((N : ℝ≥0) * (2 * β * T) ^ 2) (P.map (finiteRows (N := N) X)) := by
    rw [hMap]
    exact hasSubgaussianMGF_clipped_rows hd β _ T
  have h := hSG.of_map (measurable_finiteRows hm).aemeasurable
  apply h.congr
  apply Eventually.of_forall
  intro z
  exact congrArg₂ (· - ·) (hEq z) hE.symm

end
end LeanPractice.PathOverlap.Internal
