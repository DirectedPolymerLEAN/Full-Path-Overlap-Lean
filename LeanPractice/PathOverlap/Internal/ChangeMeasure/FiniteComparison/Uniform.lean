module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.Interior
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.Terminal
public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.Tolerance
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! One joint generic comparison, with epsilon and scale before all exterior
points. No condition on K 0 or pointwise lower bound on u is assumed. -/
open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
public section

/-- Both interior and terminal short-span sums have the same uniform choices.
The inclusive cumulative hypotheses include duration zero. The separate equality
u 0=1 is unnecessary for this generic statement; zero-duration terms remain. -/
theorem exists_uniform_short_span_comparison
    (K u : ℕ → ℝ) (cK CK cU CU : ℝ)
    (hcK : 0<cK) (hCK : 0<CK) (hcU : 0<cU) (hCU : 0<CU)
    (hu : ∀n,0≤u n)
    (hKlo : ∀n:ℕ,0<n → cK/((n:ℝ)+1)^(3/2:ℝ)≤K n)
    (hKhi : ∀n:ℕ,0<n → K n≤CK/((n:ℝ)+1)^(3/2:ℝ))
    (hUlo : ∀n:ℕ,cU*Real.sqrt ((n:ℝ)+1)≤∑t∈Finset.range (n+1),u t)
    (hUhi : ∀n:ℕ,(∑t∈Finset.range (n+1),u t)≤CU*Real.sqrt ((n:ℝ)+1))
    (rho : ℝ) (hrho : 0<rho) :
    ∃ epsilon : ℝ,0<epsilon ∧ epsilon≤1/4 ∧ ∃ L0 : ℕ+,4≤L0.val ∧
      ∀ L : ℕ+,L0≤L →
        (∀s p q : ℕ,p≤s → s+L.val+1≤q →
          (∑a∈Finset.Icc (s+1) (s+L.val),∑b∈Finset.Icc a (s+L.val),
            if ((b-a:ℕ):ℝ)≤epsilon*(L.val:ℝ) then K (a-p)*u (b-a)*K (q-b) else 0) ≤
          rho*(∑a∈Finset.Icc (s+1) (s+L.val),∑b∈Finset.Icc a (s+L.val),
            K (a-p)*u (b-a)*K (q-b))) ∧
        (∀s p : ℕ,p≤s →
          (∑a∈Finset.Icc (s+1) (s+L.val),
            if ((s+L.val-a:ℕ):ℝ)≤epsilon*(L.val:ℝ) then K (a-p)*u (s+L.val-a) else 0) ≤
          rho*(∑a∈Finset.Icc (s+1) (s+L.val),K (a-p)*u (s+L.val-a))) := by
  obtain ⟨epsilon,heps,hepsquarter,L0,hL04,hcut⟩ :=
    exists_uniform_coefficient_cutoff u cK CK cU CU hcK hCK hcU hCU hu hUlo hUhi rho hrho
  refine ⟨epsilon,heps,hepsquarter,L0,hL04,?_⟩
  intro L hL
  have hL4 : 4≤L.val := hL04.trans hL
  let r := ⌊epsilon*(L.val:ℝ)⌋₊
  let beta := (3*CK/cK)*((∑t∈Finset.range (r+1),u t)/(∑t∈Finset.range (L.val/4+1),u t))
  have hc := hcut L hL
  change r≤L.val/4 ∧ 2*beta≤rho at hc
  have hU : 0<∑t∈Finset.range (L.val/4+1),u t :=
    (mul_pos hcU (Real.sqrt_pos.mpr (by positivity))).trans_le (hUlo (L.val/4))
  have hbeta : 0≤beta :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hCK.le) hcK.le)
      (div_nonneg (Finset.sum_nonneg (fun t _ => hu t)) hU.le)
  have hfloor (t : ℕ) : (t:ℝ)≤epsilon*(L.val:ℝ) ↔ t≤r :=
    (Nat.le_floor_iff (by positivity)).symm
  have hk (n : ℕ) (hn : 0<n) : 0≤K n :=
    (div_nonneg hcK.le (Real.rpow_nonneg (by positivity) _)).trans (hKlo n hn)
  constructor
  · intro s p q hp hq
    simp only [hfloor]
    have h := interior_short_le K u cK CK hcK hCK.le hu hKlo hKhi L.val s p q r
      hL4 hp hq hc.1 hU
    apply h.trans
    apply mul_le_mul_of_nonneg_right hc.2
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro b hb
    obtain ⟨ha0,_⟩ := Finset.mem_Icc.mp ha
    obtain ⟨_,hbR⟩ := Finset.mem_Icc.mp hb
    exact mul_nonneg (mul_nonneg (hk (a-p) (by omega)) (hu (b-a))) (hk (q-b) (by omega))
  · intro s p hp
    simp only [hfloor]
    have h := terminal_short_le K u cK CK hcK hCK.le hu hKlo hKhi L.val s p r
      hL4 hp hc.1 hU
    apply h.trans
    apply mul_le_mul_of_nonneg_right (le_trans (by linarith only [hbeta]) hc.2)
    apply Finset.sum_nonneg
    intro a ha
    have ha0 := (Finset.mem_Icc.mp ha).1
    exact mul_nonneg (hk (a-p) (by omega)) (hu (s+L.val-a))

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
