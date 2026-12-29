module

public import LeanPractice.PathOverlap.Internal.LocalFreeEnergy
import LeanPractice.PathOverlap.Internal.QuantitativeTemperature.Secant
import all LeanPractice.PathOverlap.Internal.FreeEnergyOverlapAverage
import all LeanPractice.PathOverlap.Internal.FreeEnergyDerivative
import LeanPractice.PathOverlap.Internal.FiniteFreeEnergyCompatibility
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Restore the deleted layer and integrate its response. This adapts the
product-space calculation of FreeEnergyOverlapAverage and the derivative
identity of FreeEnergyDerivative. The restored probabilities depend on the
same disorder as the observable. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap.Internal.QuantitativeGap

noncomputable section

private def layerResponse {d N : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (m : ℝ) (η : SiteIndex d → ℝ) (k : Fin N) : ℝ :=
  ∑ x ∈ layerSites (d := d) k, (m - η (k.val, x)) * polymerMarginal hd ν β η k x

private theorem restoration_response {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    {X : SiteIndex d → α → ℝ} (hm : ∀ j, Measurable (X j)) (hi : ∀ j, Integrable (X j) P)
    (hind : iIndepFun X P) (k : Fin N) (m B : ℝ)
    (hDefect : ∀ (π : (layerSites (d := d) k : Set (LatticeSite d)) → ℝ),
      (∀ i, 0 ≤ π i) → (∑ i, π i) = 1 →
      let Y := fun (i : (layerSites (d := d) k : Set (LatticeSite d))) z =>
        siteFactor ν β (X (k.val, i.val) z)
      let Z := fun z => ∑ i, π i * Y i z;
      -(∫ z, Real.log (Z z) ∂P) ≤
        B * (∫ z, (∑ i, (m - X (k.val, i.val) z) * (π i * Y i z / Z z)) ∂P)) :
    (∫ z, Real.log (normalizedPartition hd ν β (eraseLayer ν β k.val (fun j => X j z)) N) ∂P) -
      (∫ z, Real.log (normalizedPartition hd ν β (fun j => X j z) N) ∂P) ≤
      B * (∫ z, layerResponse hd ν β m (fun j => X j z) k ∂P) := by
  let S : Set (SiteIndex d) := {j | j.1 = k.val}
  let Xr : SiteIndex d → α × α → ℝ := refresh S X
  let E (z : α) := eraseLayer ν β k.val (fun j => X j z)
  let A (z : α) := Real.log (normalizedPartition hd ν β (E z) N)
  let L (w : α × α) := Real.log (normalizedPartition hd ν β (fun j => Xr j w) N)
  let O (w : α × α) := layerResponse hd ν β m (fun j => Xr j w) k
  let D (w : α × α) := A w.1 - L w
  have hA : Integrable A P :=
    integrable_log_normalizedPartition hd ν β (integrable_eraseLayer ν β hi k.val)
      (measurable_eraseLayer ν β hm k.val) N
  have hA' : Integrable (fun w : α × α => A w.1) (P.prod P) :=
    ((measurePreserving_fst (μ := P) (ν := P)).integrable_comp hA.aestronglyMeasurable).2 hA
  have hL : Integrable L (P.prod P) :=
    integrable_log_normalizedPartition hd ν β (integrable_refresh S hi)
      (measurable_refresh S hm) N
  have hO : Integrable O (P.prod P) := by
    exact integrable_finsetSum _ fun x _ => integrable_site_response hd ν β
      (measurable_refresh S hm) (integrable_refresh S hi) k x m
  have hD : Integrable D (P.prod P) := hA'.sub hL
  have hDist := identDistrib_refresh S hm hind
  have hmL : Measurable (fun e : SiteIndex d → ℝ => Real.log (normalizedPartition hd ν β e N)) :=
    (measurable_normalizedPartition hd ν β
      (η := fun j (e : SiteIndex d → ℝ) => e j) measurable_pi_apply N).log
  have hmO : Measurable (fun e : SiteIndex d → ℝ => layerResponse hd ν β m e k) := by
    unfold layerResponse
    exact Finset.measurable_sum _ fun x _ =>
      (measurable_const.sub (measurable_pi_apply (k.val, x))).mul
        (measurable_polymerMarginal hd ν β (η := fun j (e : SiteIndex d → ℝ) => e j)
          measurable_pi_apply k x)
  have hLI : (∫ z, Real.log (normalizedPartition hd ν β (fun j => X j z) N) ∂P) =
      ∫ w, L w ∂(P.prod P) := (hDist.comp hmL).integral_eq
  have hOI : (∫ z, layerResponse hd ν β m (fun j => X j z) k ∂P) =
      ∫ w, O w ∂(P.prod P) := (hDist.comp hmO).integral_eq
  have hDI : (∫ w, D w ∂(P.prod P)) = (∫ z, A z ∂P) - ∫ w, L w ∂(P.prod P) := by
    dsimp only [D]
    rw [integral_sub hA' hL, integral_fun_fst]
    simp

  -- Fix the retained disorder before applying the estimate to the refreshed layer.
  have hInner (z : α) :
      (∫ z', D (z, z') ∂P) ≤ B * (∫ z', O (z, z') ∂P) := by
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
    have hresponse (z' : α) : O (z, z') =
        ∑ i : ι, (m - X (k.val, i.val) z') * (π i * Y i z' / Z z') := by
      dsimp only [O, layerResponse]
      rw [← Finset.sum_coe_sort (layerSites (d := d) k)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hR z').2.2 i]
      simp only [Xr, refresh, S, Set.mem_ofPred_eq, ite_true]
    have hr := hDefect π
      (fun i => (polymerMarginal_bounds hd ν β (E z) k i.val).1)
      (sum_layer_marginal hd ν β (E z) k)
    simpa only [hlog, hresponse, integral_neg] using hr

  have hProd : (∫ w, D w ∂(P.prod P)) ≤ B * (∫ w, O w ∂(P.prod P)) := by
    rw [integral_prod _ hD, integral_prod _ hO]
    calc
      (∫ z, ∫ z', D (z, z') ∂P ∂P) ≤
          ∫ z, B * (∫ z', O (z, z') ∂P) ∂P :=
        integral_mono hD.integral_prod_left
          (hO.integral_prod_left.const_mul B) hInner
      _ = _ := integral_const_mul _ _
  rw [hLI, hOI, ← hDI]
  exact hProd

private theorem total_increment {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {d n : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    {X : SiteIndex d → α → ℝ} (hm : ∀ j, Measurable (X j)) (hi : ∀ j, Integrable (X j) P)
    (m B u : ℝ)
    (hstep : ∀ k : Fin (n+1), u ≤ B * ∫ z, layerResponse hd ν β m (fun j => X j z) k ∂P) :
    u ≤ B * (m - (∫ z, rawEnergyAverage (fun j => X j z) (n+1) β.val ∂P) / ↑(n+1 : ℕ)) := by
  let R (k : Fin (n+1)) (z : α) := layerResponse hd ν β m (fun j => X j z) k
  let E (z : α) := rawEnergyAverage (fun j => X j z) (n+1) β.val
  have hiR (k : Fin (n+1)) : Integrable (R k) P :=
    integrable_finsetSum _ fun x _ => integrable_site_response hd ν β hm hi k x m
  have hp (z : α) : (∑ k, R k z) = ↑(n+1 : ℕ) * m - E z :=
    sum_site_response hd ν β (fun j => X j z) m
  have hiE : Integrable E P := by
    have h := (integrable_const (μ := P) (↑(n+1 : ℕ) * m)).sub
      (integrable_finsetSum Finset.univ fun k _ => hiR k)
    change Integrable (fun z => ↑(n+1 : ℕ) * m - ∑ k, R k z) P at h
    simpa only [hp, sub_sub_cancel] using h
  have hs : ↑(n+1 : ℕ) * u ≤ B * (↑(n+1 : ℕ) * m - ∫ z, E z ∂P) := by
    calc
      ↑(n+1 : ℕ) * u = ∑ _k : Fin (n+1), u := by simp
      _ ≤ ∑ k : Fin (n+1), B * ∫ z, R k z ∂P := Finset.sum_le_sum fun k _ => hstep k
      _ = _ := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ (fun k _ => hiR k)]
        simp_rw [hp]
        rw [integral_sub (integrable_const _) hiE, integral_const, probReal_univ, one_smul]
  have hn : 0 < (↑(n+1 : ℕ) : ℝ) := Nat.cast_pos.mpr n.zero_lt_succ
  exact (le_div_iff₀' hn).mpr hs |>.trans_eq (by dsimp only [E]; field_simp)

/-- Compression at every layer followed by averaging and summing in the horizon. -/
public theorem secant_of_layer {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (s β : AdmissibleTemperature ν) (hs : s.val < β.val) {B : ℝ} (hB : 0 < B)
    (hLayer : ∀ (ι : Type) [Fintype ι] (π : ι → ℝ), (∀ i, 0 ≤ π i) → (∑ i, π i) = 1 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : ι → Ω → ℝ), iIndepFun ω P → (∀ i, IdentDistrib (ω i) id P ν) →
      let Y := fun i z => Real.exp (β.val * ω i z - cgf id ν β.val)
      let Z := fun z => ∑ i, π i * Y i z;
      -(∫ z, Real.log (Z z) ∂P) ≤ B * (∫ z, (∑ i, (deriv (cgf id ν) β.val - ω i z) *
        (π i * Y i z / Z z)) ∂P)) :
    let f := originalFreeEnergy hd ν hmean hsecond hexp;
    -normalizedFreeEnergy hd ν hmean hsecond hexp β ≤
      B * (deriv (cgf id ν) β.val - (f β - f s) / (β.val - s.val)) := by
  intro f
  let Ω := (ℕ+ × LatticeSite d) → ℝ
  let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let j : SiteIndex d → ℕ+ × LatticeSite d :=
    fun a => (⟨a.1 + 1, Nat.succ_pos _⟩, a.2)
  have hj : Function.Injective j := by
    intro a b h
    apply Prod.ext
    · exact Nat.add_right_cancel (congrArg (fun a : ℕ+ × LatticeSite d => a.1.val) h)
    · exact congrArg (fun a : ℕ+ × LatticeSite d => a.2) h
  let X (i : SiteIndex d) (z : Ω) := z (j i)
  have hXi : iIndepFun X P := (canonical_disorder_iIndepFun d ν).precomp hj
  have hXL (i) : IdentDistrib (X i) id P ν := canonical_disorder_identDistrib d ν (j i)
  have hm (i) : Measurable (X i) := measurable_pi_apply _
  have hi (i) : Integrable (X i) P :=
    (hXL i).integrable_iff.2 (integrable_disorder_id hexp)
  let g := canonicalFiniteCoordinate hd ν hexp
  let m := deriv (cgf id ν) β.val
  let R (n : ℕ+) := m - deriv (g n) β.val
  let L (n : ℕ) := ∫ z, Real.log (normalizedPartition hd ν β (fun i => X i z) n) ∂P
  have hstep (n : ℕ) : L n - L (n+1) ≤ B * R ⟨n+1, n.zero_lt_succ⟩ := by
    have hD : HasDerivAt (g ⟨n+1,n.zero_lt_succ⟩)
        ((∫ z, rawEnergyAverage (fun i => X i z) (n+1) β.val ∂P) / ↑(n+1 : ℕ)) β.val :=
      (hasDerivAt_expectedRawLog hd hm hi (n+1) β.val).div_const _
    dsimp only [R]
    rw [hD.deriv]
    refine total_increment (n := n) hd ν β hm hi m B _ ?_
    intro k
    refine (sub_le_sub_right (expected_log_compression hd ν β hm hi hXi hXL k) _).trans ?_
    apply restoration_response hd ν β hm hi hXi k m B
    intro π hπ₀ hπ
    let ι := (layerSites (d := d) k : Set (LatticeSite d))
    let a (i : ι) : SiteIndex d := (k.val, i.val)
    have ha : Function.Injective a := fun _ _ he => Subtype.ext (congrArg Prod.snd he)
    exact hLayer ι π hπ₀ hπ Ω P (fun i => X (a i)) (hXi.precomp ha) (fun i => hXL (a i))
  have hsum (n : ℕ) : -L n ≤ B * ∑ i : Fin n, R ⟨i.val+1, i.val.zero_lt_succ⟩ := by
    induction n with
    | zero => simp [L, normalizedPartition_zero]
    | succ n ih =>
      calc
        -L (n+1) = -L n + (L n - L (n+1)) := by ring
        _ ≤ _ := (add_le_add ih (hstep n)).trans_eq (by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          ring)
  rw [← div_one B]
  refine QuantitativeTemperature.limit_gap_at_pair g R s.val β.val (f s) (f β)
    (cgf id ν β.val) m B 1 hs zero_lt_one hB.le
    (canonicalFiniteCoordinate_convex hd ν hexp)
    (fun N => canonicalFiniteCoordinate_differentiable hd ν hexp N β.val)
    (canonicalFiniteCoordinate_tendsto hd ν hmean hsecond hexp s)
    (canonicalFiniteCoordinate_tendsto hd ν hmean hsecond hexp β)
    (fun _ => by rw [one_mul]) ?_
  intro N
  let H (n : ↥(Finset.Icc (1 : ℕ) N.val)) :=
    R ⟨n.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp n.property).1⟩
  have heq : g N β.val - cgf id ν β.val = L N.val / (N.val : ℝ) := by
    rw [show g N β.val = _ from canonicalFiniteCoordinate_eq hd ν hexp P
      (fun i z => z i) (canonical_disorder_iIndepFun d ν) (canonical_disorder_identDistrib d ν) N β]
    change normalizedFiniteFreeEnergy hd ν P _ hexp _ _ N β = _
    rw [normalizedFiniteFreeEnergy_eq_pilot]
    change (if N.val = 0 then 0 else L N.val / (N.val : ℝ)) = _
    exact ite_eq_right N.property.ne'
  rw [heq, ← neg_div]
  calc
    _ ≤ (B * ∑ i : Fin N.val, H (timeIndexEquiv N.val i)) / (N.val : ℝ) :=
      div_le_div_of_nonneg_right (hsum N.val) (Nat.cast_nonneg _)
    _ = _ := by rw [(timeIndexEquiv N.val).sum_comp H]; exact div_mul_eq_mul_div _ _ _ |>.symm

end
end LeanPractice.PathOverlap.Internal.QuantitativeGap
