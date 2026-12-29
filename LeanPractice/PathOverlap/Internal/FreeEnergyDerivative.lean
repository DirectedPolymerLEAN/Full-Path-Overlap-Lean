module

public import LeanPractice.PathOverlap.Frozen.RawFiniteFreeEnergy
import all LeanPractice.PathOverlap.Internal.FreeEnergyOverlapAverage
import LeanPractice.PathOverlap.Internal.ScalarResponse
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology

namespace LeanPractice.PathOverlap.Internal

universe u

noncomputable section

private def pathEnergy {d N : ℕ} (η : SiteIndex d → ℝ) (s : WalkSteps d N) : ℝ :=
  ∑ k : Fin N, η (k.val, walkPosition s k)

private def rawLog {d : ℕ} (η : SiteIndex d → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  Real.log ((∑ s : WalkSteps d N, Real.exp (t * pathEnergy η s)) / (2 * (d : ℝ)) ^ N)

private def rawEnergyAverage {d : ℕ} (η : SiteIndex d → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (∑ s : WalkSteps d N, pathEnergy η s * Real.exp (t * pathEnergy η s)) /
    (∑ s : WalkSteps d N, Real.exp (t * pathEnergy η s))

private theorem sum_exp_path_pos {d N : ℕ} (hd : 0 < d) (η : SiteIndex d → ℝ) (t : ℝ) :
    0 < ∑ s : WalkSteps d N, Real.exp (t * pathEnergy η s) := by
  let : NeZero d := ⟨hd.ne'⟩
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem hasDerivAt_rawLog {d : ℕ} (hd : 0 < d) (η : SiteIndex d → ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (rawLog η N) (rawEnergyAverage η N t) t := by
  have hS : HasDerivAt (fun r => ∑ s : WalkSteps d N, Real.exp (r * pathEnergy η s))
      (∑ s : WalkSteps d N, pathEnergy η s * Real.exp (t * pathEnergy η s)) t := by
    apply HasDerivAt.fun_sum
    intro s _
    simpa only [mul_comm] using (hasDerivAt_mul_const (x := t) (pathEnergy η s)).exp
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hc : 0 < (2 * (d : ℝ)) ^ N := by positivity
  have hpos : 0 < (∑ s : WalkSteps d N, Real.exp (t * pathEnergy η s)) / (2 * (d : ℝ)) ^ N :=
    div_pos (sum_exp_path_pos hd η t) hc
  have h := (hS.div_const ((2 * (d : ℝ)) ^ N)).log hpos.ne'
  change HasDerivAt (fun r => rawLog η N r) (rawEnergyAverage η N t) t
  simpa only [rawLog, rawEnergyAverage, div_div_div_cancel_right₀ hc.ne'] using h

private theorem rawEnergyAverage_bound {d : ℕ} (hd : 0 < d) (η : SiteIndex d → ℝ)
    (N : ℕ) (t : ℝ) : ‖rawEnergyAverage η N t‖ ≤ ∑ s : WalkSteps d N, |pathEnergy η s| := by
  let B := ∑ s : WalkSteps d N, |pathEnergy η s|
  have hpos := sum_exp_path_pos (N := N) hd η t
  rw [rawEnergyAverage, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).2
  change |∑ s : WalkSteps d N, pathEnergy η s * Real.exp (t * pathEnergy η s)| ≤
    B * ∑ s : WalkSteps d N, Real.exp (t * pathEnergy η s)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun s _ => abs_nonneg (pathEnergy η s)) (Finset.mem_univ s))
    (Real.exp_nonneg _)

private theorem hasDerivAt_expectedRawLog {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) {P : Measure Ω} {X : SiteIndex d → Ω → ℝ}
    (hm : ∀ j, Measurable (X j)) (hi : ∀ j, Integrable (X j) P) (N : ℕ) (β : ℝ) :
    HasDerivAt (fun t => ∫ z, rawLog (fun j => X j z) N t ∂P)
      (∫ z, rawEnergyAverage (fun j => X j z) N β ∂P) β := by
  let : NeZero d := ⟨hd.ne'⟩
  let E (s : WalkSteps d N) (z : Ω) := pathEnergy (fun j => X j z) s
  have hmE (s : WalkSteps d N) : Measurable (E s) :=
    Finset.measurable_sum _ fun k _ => hm (k.val, walkPosition s k)
  have hiE (s : WalkSteps d N) : Integrable (E s) P :=
    integrable_finsetSum _ fun k _ => hi (k.val, walkPosition s k)
  have hW (t : ℝ) (s : WalkSteps d N) : Measurable (fun z => Real.exp (t * E s z)) :=
    ((hmE s).const_mul t).exp
  have hF (t : ℝ) : Measurable (fun z => rawLog (fun j => X j z) N t) :=
    ((Finset.measurable_sum _ fun s _ => hW t s).div_const _).log
  have hG : Measurable (fun z => rawEnergyAverage (fun j => X j z) N β) :=
    (Finset.measurable_sum _ fun s _ => (hmE s).mul (hW β s)).div
      (Finset.measurable_sum _ fun s _ => hW β s)
  have hInt : Integrable (fun z => rawLog (fun j => X j z) N β) P := by
    have h := integrable_log_mean_exp (fun s => (hiE s).const_mul β)
      (fun s => (hmE s).const_mul β)
    simpa only [rawLog, E, card_walkSteps] using h
  have hBound : Integrable (fun z => ∑ s : WalkSteps d N, |E s z|) P :=
    integrable_finsetSum _ fun s _ => (hiE s).abs
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    (F := fun t z => rawLog (fun j => X j z) N t)
    (F' := fun t z => rawEnergyAverage (fun j => X j z) N t)
    univ_mem (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hInt hG.aestronglyMeasurable
    (Eventually.of_forall fun z t _ => rawEnergyAverage_bound hd (fun j => X j z) N t)
    hBound (Eventually.of_forall fun z t _ => hasDerivAt_rawLog hd (fun j => X j z) N t)).2

private theorem pathWeight_factor {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : SiteIndex d → ℝ) (s : WalkSteps d N) :
    pathWeight hd ν β η s =
      Real.exp (-(N : ℝ) * cgf id ν β.val) * Real.exp (β.val * pathEnergy η s) := by
  unfold pathWeight
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  simp only [pathEnergy, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem rawEnergyAverage_eq {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : SiteIndex d → ℝ) (N : ℕ) :
    rawEnergyAverage η N β.val =
      ∑ k : Fin N, ∑ x ∈ layerSites (d := d) k, η (k.val, x) * polymerMarginal hd ν β η k x := by
  let W (s : WalkSteps d N) := pathWeight hd ν β η s
  let T := ∑ s : WalkSteps d N, W s
  let M := ∑ s : WalkSteps d N, pathEnergy η s * W s
  let factor := Real.exp (-(N : ℝ) * cgf id ν β.val)
  have hW (s : WalkSteps d N) : W s = factor * Real.exp (β.val * pathEnergy η s) :=
    pathWeight_factor hd ν β η s
  have hT : T = factor * ∑ s : WalkSteps d N, Real.exp (β.val * pathEnergy η s) := by
    simp only [T, hW, Finset.mul_sum]
  have hM : M = factor * ∑ s : WalkSteps d N, pathEnergy η s * Real.exp (β.val * pathEnergy η s) := by
    dsimp only [M]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [hW, mul_left_comm]
  have hRaw : rawEnergyAverage η N β.val = M / T := by
    rw [hM, hT, mul_div_mul_left _ _ (Real.exp_pos (-(N : ℝ) * cgf id ν β.val)).ne']
    rfl
  have hTime : M = ∑ k : Fin N, ∑ s : WalkSteps d N, η (k.val, walkPosition s k) * W s := by
    simp only [M, pathEnergy, Finset.sum_mul]
    exact Finset.sum_comm
  have hGroup (k : Fin N) :
      (∑ s : WalkSteps d N, η (k.val, walkPosition s k) * W s) / T =
        ∑ x ∈ layerSites (d := d) k, η (k.val, x) * polymerMarginal hd ν β η k x := by
    let S := layerSites (d := d) k
    let g (s : WalkSteps d N) := η (k.val, walkPosition s k) * W s
    let q (x : LatticeSite d) := polymerMarginal hd ν β η k x
    change (∑ s, g s) / T = ∑ x ∈ S, η (k.val, x) * q x
    calc
      (∑ s, g s) / T =
          (∑ x : (S : Set (LatticeSite d)),
            ∑ s : WalkSteps d N, if walkPosition s k = x.val then g s else 0) / T :=
        congrArg (· / T) (sum_by_layer k g).symm
      _ = ∑ x : (S : Set (LatticeSite d)), η (k.val, x.val) * q x.val := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        change (∑ s : WalkSteps d N, if walkPosition s k = x.val then g s else 0) / T =
          η (k.val, x.val) *
            ((∑ s : WalkSteps d N, if walkPosition s k = x.val then W s else 0) / T)
        rw [← mul_div_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : walkPosition s k = x.val
        · simp only [ite_eq_left hs]
          simp only [g, hs]
        · simp only [ite_eq_right hs, mul_zero]
      _ = ∑ x ∈ S, η (k.val, x) * q x := Finset.sum_coe_sort S (fun x => η (k.val, x) * q x)
  rw [hRaw, hTime, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => hGroup k

private def replaceSite {d : ℕ} (j : SiteIndex d) (u : ℝ) (η : SiteIndex d → ℝ)
    (i : SiteIndex d) : ℝ :=
  if i = j then u else η i

private theorem pathWeight_replaceSite {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : SiteIndex d → ℝ) (k : Fin N) (x : LatticeSite d) (u : ℝ) (s : WalkSteps d N) :
    pathWeight hd ν β (replaceSite (k.val, x) u η) s =
      (if walkPosition s k = x then siteFactor ν β u else 1) *
        pathWeight hd ν β (replaceSite (k.val, x) (cgf id ν β.val / β.val) η) s := by
  let zeroWeight := cgf id ν β.val / β.val
  let F (v : ℝ) (j : Fin N) :=
    siteFactor ν β (replaceSite (k.val, x) v η (j.val, walkPosition s j))
  change (∏ j : Fin N, F u j) =
    (if walkPosition s k = x then siteFactor ν β u else 1) * ∏ j : Fin N, F zeroWeight j
  rw [← Finset.mul_prod_erase Finset.univ (F u) (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (F zeroWeight) (Finset.mem_univ k)]
  have hprod : (∏ j ∈ Finset.univ.erase k, F u j) =
      ∏ j ∈ Finset.univ.erase k, F zeroWeight j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjk : j.val ≠ k.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hsite : (j.val, walkPosition s j) ≠ (k.val, x) := fun h => hjk (congrArg Prod.fst h)
    simp only [F, replaceSite, ite_eq_right hsite]
  have hneutral : siteFactor ν β zeroWeight = 1 := by
    unfold siteFactor zeroWeight
    rw [mul_div_cancel₀ _ β.property.1.ne', sub_self, Real.exp_zero]
  rw [hprod]
  by_cases hs : walkPosition s k = x
  · simp only [F, replaceSite, hs, ite_true, hneutral, one_mul]
  · have hsite : (k.val, walkPosition s k) ≠ (k.val, x) := fun h => hs (congrArg Prod.snd h)
    simp only [F, replaceSite, ite_eq_right hsite, ite_eq_right hs, one_mul]

private theorem marginal_replaceSite {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (η : SiteIndex d → ℝ) (k : Fin N) (x : LatticeSite d) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ 0 < A + C ∧
      ∀ u : ℝ, polymerMarginal hd ν β (replaceSite (k.val, x) u η) k x =
        A * siteFactor ν β u / (C + A * siteFactor ν β u) := by
  let e := replaceSite (k.val, x) (cgf id ν β.val / β.val) η
  let W (s : WalkSteps d N) := pathWeight hd ν β e s
  let A := ∑ s : WalkSteps d N, if walkPosition s k = x then W s else 0
  let C := ∑ s : WalkSteps d N, if walkPosition s k = x then 0 else W s
  have hW (s : WalkSteps d N) : 0 ≤ W s := (pathWeight_pos hd ν β e s).le
  have hA : 0 ≤ A := Finset.sum_nonneg fun s _ => by split_ifs <;> first | exact hW s | rfl
  have hC : 0 ≤ C := Finset.sum_nonneg fun s _ => by split_ifs <;> first | exact hW s | rfl
  have hAC : A + C = ∑ s : WalkSteps d N, W s := by
    dsimp only [A, C]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  refine ⟨A, C, hA, hC, hAC ▸ ?_, ?_⟩
  · exact sum_pathWeight_pos hd ν β e
  intro u
  let Y := siteFactor ν β u
  let W' (s : WalkSteps d N) := pathWeight hd ν β (replaceSite (k.val, x) u η) s
  have hW' (s : WalkSteps d N) : W' s = (if walkPosition s k = x then Y else 1) * W s :=
    pathWeight_replaceSite hd ν β η k x u s
  have hNum : (∑ s : WalkSteps d N, if walkPosition s k = x then W' s else 0) = A * Y := by
    dsimp only [A]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : walkPosition s k = x
    · simp only [hW', ite_eq_left hs, mul_comm Y]
    · simp only [ite_eq_right hs, zero_mul]
  have hDen : (∑ s : WalkSteps d N, W' s) = C + A * Y := by
    dsimp only [C, A]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : walkPosition s k = x
    · simp only [hW', ite_eq_left hs, zero_add, mul_comm Y]
    · simp only [hW', ite_eq_right hs, one_mul, zero_mul, add_zero]
  change ((∑ s : WalkSteps d N, if walkPosition s k = x then W' s else 0) /
      (∑ s : WalkSteps d N, W' s)) = A * Y / (C + A * Y)
  rw [hNum, hDen]

private theorem integrable_marginal_sq {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) {X : SiteIndex d → α → ℝ}
    (hm : ∀ j, Measurable (X j)) (k : Fin N) (x : LatticeSite d) :
    Integrable (fun z => (polymerMarginal hd ν β (fun j => X j z) k x) ^ 2) P := by
  refine (integrable_const (1 : ℝ)).mono'
    ((measurable_polymerMarginal hd ν β hm k x).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hq := polymerMarginal_bounds hd ν β (fun j => X j z) k x
  exact pow_le_one₀ hq.1 hq.2

private theorem integrable_site_response {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) {X : SiteIndex d → α → ℝ}
    (hm : ∀ j, Measurable (X j)) (hi : ∀ j, Integrable (X j) P)
    (k : Fin N) (x : LatticeSite d) (m : ℝ) :
    Integrable (fun z => (m - X (k.val, x) z) * polymerMarginal hd ν β (fun j => X j z) k x) P := by
  refine ((integrable_const m).sub (hi (k.val, x))).abs.mono'
    (((measurable_const.sub (hm (k.val, x))).mul
      (measurable_polymerMarginal hd ν β hm k x)).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  have hq := polymerMarginal_bounds hd ν β (fun j => X j z) k x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hq.2

/-- Apply the scalar estimate to a fresh value at one site and integrate over the other sites. -/
private theorem expected_site_response {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) {X : SiteIndex d → α → ℝ}
    (hm : ∀ j, Measurable (X j)) (hi : ∀ j, Integrable (X j) P)
    (hind : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (k : Fin N) (x : LatticeSite d) (c m : ℝ)
    (hScalar : ∀ A C : ℝ, 0 ≤ A → 0 ≤ C → 0 < A + C →
      let q (u : ℝ) := A * siteFactor ν β u / (C + A * siteFactor ν β u)
      c * (∫ u, q u ^ 2 ∂ν) ≤ ∫ u, (m - u) * q u ∂ν) :
    c * (∫ z, (polymerMarginal hd ν β (fun j => X j z) k x) ^ 2 ∂P) ≤
      ∫ z, (m - X (k.val, x) z) * polymerMarginal hd ν β (fun j => X j z) k x ∂P := by
  let j : SiteIndex d := (k.val, x)
  let S : Set (SiteIndex d) := {j}
  let Xr : SiteIndex d → α × α → ℝ := refresh S X
  let O (w : α × α) := (polymerMarginal hd ν β (fun i => Xr i w) k x) ^ 2
  let H (w : α × α) := (m - Xr j w) * polymerMarginal hd ν β (fun i => Xr i w) k x
  have hO : Integrable O (P.prod P) := integrable_marginal_sq hd ν β (measurable_refresh S hm) k x
  have hH : Integrable H (P.prod P) :=
    integrable_site_response hd ν β (measurable_refresh S hm) (integrable_refresh S hi) k x m
  have hmarg : Measurable (fun e : SiteIndex d → ℝ => polymerMarginal hd ν β e k x) :=
    measurable_polymerMarginal hd ν β (η := fun i (e : SiteIndex d → ℝ) => e i)
      measurable_pi_apply k x
  have hDist := identDistrib_refresh S hm hind
  have hEqO :
      (∫ z, (polymerMarginal hd ν β (fun i => X i z) k x) ^ 2 ∂P) = ∫ w, O w ∂(P.prod P) :=
    (hDist.comp (hmarg.pow_const 2)).integral_eq
  have hEqH :
      (∫ z, (m - X j z) * polymerMarginal hd ν β (fun i => X i z) k x ∂P) =
        ∫ w, H w ∂(P.prod P) :=
    (hDist.comp ((measurable_const.sub (measurable_pi_apply j)).mul hmarg)).integral_eq
  have hInner (z : α) : c * (∫ z', O (z, z') ∂P) ≤ ∫ z', H (z, z') ∂P := by
    obtain ⟨A, C, hA, hC, hAC, hrepr⟩ := marginal_replaceSite hd ν β (fun i => X i z) k x
    let q (u : ℝ) := A * siteFactor ν β u / (C + A * siteFactor ν β u)
    have hRep (z' : α) : (fun i => Xr i (z, z')) =
        replaceSite j (X j z') (fun i => X i z) := by
      funext i
      by_cases hj : i = j
      · simp [Xr, S, refresh, replaceSite, hj]
      · simp [Xr, S, refresh, replaceSite, hj]
    have hQ (z' : α) :
        polymerMarginal hd ν β (fun i => Xr i (z, z')) k x = q (X j z') := by
      rw [hRep]
      exact hrepr (X j z')
    have hXr (z' : α) : Xr j (z, z') = X j z' := by simp [Xr, S, refresh]
    have hMq : Measurable q := by unfold q siteFactor; fun_prop
    have hMh : Measurable (fun u : ℝ => (m - u) * q u) :=
      ((measurable_const : Measurable (fun _ : ℝ => m)).sub measurable_id).mul hMq
    have hQlaw : (∫ z', q (X j z') ^ 2 ∂P) = ∫ u, q u ^ 2 ∂ν :=
      ((hLaw j).comp (hMq.pow_const 2)).integral_eq
    have hHlaw : (∫ z', (m - X j z') * q (X j z') ∂P) = ∫ u, (m - u) * q u ∂ν :=
      ((hLaw j).comp hMh).integral_eq
    dsimp only [O, H]
    simp_rw [hQ, hXr]
    rw [hQlaw, hHlaw]
    exact hScalar A C hA hC hAC
  change c * (∫ z, (polymerMarginal hd ν β (fun i => X i z) k x) ^ 2 ∂P) ≤
    ∫ z, (m - X j z) * polymerMarginal hd ν β (fun i => X i z) k x ∂P
  rw [hEqO, hEqH, integral_prod _ hO, integral_prod _ hH, ← integral_const_mul]
  exact integral_mono (hO.integral_prod_left.const_mul c) hH.integral_prod_left hInner

private theorem layer_marginals_sum {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (η : SiteIndex d → ℝ) (k : Fin N) :
    (∑ x ∈ layerSites (d := d) k, polymerMarginal hd ν β η k x) = 1 := by
  rw [← Finset.sum_coe_sort (layerSites (d := d) k) (polymerMarginal hd ν β η k)]
  exact sum_layer_marginal hd ν β η k

private theorem sum_site_response {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (η : SiteIndex d → ℝ) (m : ℝ) :
    (∑ k : Fin N, ∑ x ∈ layerSites (d := d) k,
      (m - η (k.val, x)) * polymerMarginal hd ν β η k x) =
      (N : ℝ) * m - rawEnergyAverage η N β.val := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, layer_marginals_sum,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    rawEnergyAverage_eq hd ν β η N]

private theorem expected_overlap_response {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    {X : SiteIndex d → α → ℝ} (hm : ∀ j, Measurable (X j)) (hi : ∀ j, Integrable (X j) P)
    (hind : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν) (c m : ℝ)
    (hScalar : ∀ A C : ℝ, 0 ≤ A → 0 ≤ C → 0 < A + C →
      let q (u : ℝ) := A * siteFactor ν β u / (C + A * siteFactor ν β u)
      c * (∫ u, q u ^ 2 ∂ν) ≤ ∫ u, (m - u) * q u ∂ν) :
    c * (∫ z, fullPathOverlap hd ν β (fun j => X j z) N hN ∂P) ≤
      m - (∫ z, rawEnergyAverage (fun j => X j z) N β.val ∂P) / (N : ℝ) := by
  let q (k : Fin N) (x : LatticeSite d) (z : α) := polymerMarginal hd ν β (fun j => X j z) k x
  let H (k : Fin N) (x : LatticeSite d) (z : α) := (m - X (k.val, x) z) * q k x z
  have hiQ (k : Fin N) (x : LatticeSite d) : Integrable (fun z => q k x z ^ 2) P :=
    integrable_marginal_sq hd ν β hm k x
  have hiH (k : Fin N) (x : LatticeSite d) : Integrable (H k x) P :=
    integrable_site_response hd ν β hm hi k x m
  have hSumQ (k : Fin N) :
      (∫ z, (∑ x ∈ layerSites (d := d) k, q k x z ^ 2) ∂P) =
        ∑ x ∈ layerSites (d := d) k, ∫ z, q k x z ^ 2 ∂P :=
    integral_finsetSum _ fun x _ => hiQ k x
  have hSumH (k : Fin N) :
      (∫ z, (∑ x ∈ layerSites (d := d) k, H k x z) ∂P) =
        ∑ x ∈ layerSites (d := d) k, ∫ z, H k x z ∂P :=
    integral_finsetSum _ fun x _ => hiH k x
  have hPoint (z : α) :
      (∑ k : Fin N, ∑ x ∈ layerSites (d := d) k, H k x z) =
        (N : ℝ) * m - rawEnergyAverage (fun j => X j z) N β.val :=
    sum_site_response hd ν β (fun j => X j z) m
  have hSumHint : Integrable (fun z => ∑ k : Fin N, ∑ x ∈ layerSites (d := d) k, H k x z) P :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun x _ => hiH k x
  have hEInt : Integrable (fun z => rawEnergyAverage (fun j => X j z) N β.val) P := by
    have h := (integrable_const ((N : ℝ) * m)).sub hSumHint
    change Integrable (fun z => (N : ℝ) * m - ∑ k : Fin N, ∑ x ∈ layerSites (d := d) k, H k x z) P at h
    simpa only [hPoint, sub_sub_cancel] using h
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsite (k : Fin N) (x : LatticeSite d) :
      c * (∫ z, q k x z ^ 2 ∂P) ≤ ∫ z, H k x z ∂P :=
    expected_site_response hd ν β hm hi hind hLaw k x c m hScalar
  calc
    c * (∫ z, fullPathOverlap hd ν β (fun j => X j z) N hN ∂P) =
        (∑ k : Fin N, ∑ x ∈ layerSites (d := d) k, c * ∫ z, q k x z ^ 2 ∂P) / (N : ℝ) := by
      change c * (∫ z, ((∑ k : Fin N, ∑ x ∈ layerSites (d := d) k, q k x z ^ 2) / (N : ℝ)) ∂P) = _
      rw [integral_div, integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun x _ => hiQ k x)]
      simp_rw [hSumQ, ← Finset.mul_sum]
      exact (mul_div_assoc _ _ _).symm
    _ ≤ (∑ k : Fin N, ∑ x ∈ layerSites (d := d) k, ∫ z, H k x z ∂P) / (N : ℝ) :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x _ => hsite k x) hn.le
    _ = _ := by
      simp_rw [← hSumH]
      rw [← integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun x _ => hiH k x)]
      simp_rw [hPoint]
      rw [integral_sub (integrable_const _) hEInt, integral_const]
      simp
      field_simp

set_option linter.unusedVariables false in
public theorem overlap_le_neg_free_energy_deriv :
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0)
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (βmin βmax : ℝ) (hmin : 0 < βmin) (hmax : βmin < βmax)
    (hI : Icc βmin βmax ⊆ interior (integrableExpSet id ν)),
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ) (hd : 0 < d)
        (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : (ℕ × LatticeSite d) → Ω → ℝ)
        (hIndep : iIndepFun ω P)
        (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
        (β : ℝ) (hβ : β ∈ Icc βmin βmax),
      let temp : AdmissibleTemperature ν :=
        ⟨β, lt_of_lt_of_le hmin hβ.1, interior_subset (hI hβ)⟩
      ∀ (N : ℕ) (hN : 0 < N),
        ∃ slope : ℝ,
          HasDerivAt
            (fun t => rawFiniteFreeEnergy hd ν P ω hexp hLaw N hN t - cgf id ν t)
            slope β ∧
          c * (∫ z, fullPathOverlap hd ν temp (fun j => ω j z) N hN ∂P) ≤ -slope := by
  intro ν hν hmean hsecond hexp βmin βmax hmin hmax hI
  obtain ⟨c, hc, hScalar⟩ := uniform_site_response ν hmean hsecond hexp βmin βmax hmin hmax hI
  refine ⟨c, hc, ?_⟩
  intro d hd Ω mΩ P hP ω hIndep hLaw β hβ temp N hN

  -- The countable field has simultaneous measurable versions.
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

  let D := (∫ z, rawEnergyAverage (fun j => X j z) N β ∂P) / (N : ℝ)
  let m := deriv (cgf id ν) β
  have hRaw (t : ℝ) : rawFiniteFreeEnergy hd ν P ω hexp hLaw N hN t =
      (∫ z, rawLog (fun j => X j z) N t ∂P) / (N : ℝ) := by
    change (∫ z, rawLog (fun j => ω j z) N t ∂P) / (N : ℝ) = _
    refine congrArg (fun a : ℝ => a / (N : ℝ)) (integral_congr_ae ?_)
    filter_upwards [hX] with z hz
    exact congrArg (fun η : SiteIndex d → ℝ => rawLog η N t) hz
  have hDerivRaw : HasDerivAt (fun t => rawFiniteFreeEnergy hd ν P ω hexp hLaw N hN t) D β := by
    simp only [hRaw]
    exact (hasDerivAt_expectedRawLog hd hm hInt N β).div_const _
  have hDerivCgf : HasDerivAt (cgf id ν) m β :=
    (analyticAt_cgf (hI hβ)).differentiableAt.hasDerivAt
  refine ⟨D - m, hDerivRaw.sub hDerivCgf, ?_⟩
  have hOverlap :
      (∫ z, fullPathOverlap hd ν temp (fun j => ω j z) N hN ∂P) =
        ∫ z, fullPathOverlap hd ν temp (fun j => X j z) N hN ∂P :=
    integral_congr_ae (hX.mono fun _ hz =>
      congrArg (fun η => fullPathOverlap hd ν temp η N hN) hz)
  rw [hOverlap, neg_sub]
  exact expected_overlap_response hd hN ν temp hm hInt hXi hXL c m (hScalar β hβ)

end
end LeanPractice.PathOverlap.Internal
