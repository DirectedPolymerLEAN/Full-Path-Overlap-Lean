module

public import LeanPractice.PathOverlap.Internal.PositiveCesaroMean
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Telescoping and secant estimates for genuine convex finite-volume limits. -/

open Set Filter
open scoped BigOperators Classical Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem positiveCesaroMean_eq_range (u : ℕ+ → ℝ) (N : ℕ+) :
    positiveCesaroMean u N = (∑ k ∈ Finset.range N.val, u (Nat.succPNat k)) / (N.val : ℝ) := by
  unfold positiveCesaroMean
  congr 1
  apply Finset.sum_bij (fun n _ => n.val - 1)
  · intro n _
    have hn := Finset.mem_Icc.mp n.property
    simp only [Finset.mem_range]
    omega
  · intro n _ m _ hnm
    apply Subtype.ext
    have hn := Finset.mem_Icc.mp n.property
    have hm := Finset.mem_Icc.mp m.property
    omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    refine ⟨⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _, ?_⟩
    simp only [Nat.add_sub_cancel]
  · intro n _
    apply congrArg u
    apply Subtype.ext
    have hn := Finset.mem_Icc.mp n.property
    change n.val = n.val - 1 + 1
    omega

theorem neg_le_positiveCesaroMean_of_increment (F : ℕ → ℝ) (R : ℕ+ → ℝ)
    (ε C : ℝ)
    (hstep : ∀ N : ℕ+, ((N.val : ℝ) - 1) * F (N.val - 1) - (N.val : ℝ) * F N.val ≤
      ε + C * R N) (N : ℕ+) :
    -F N.val ≤ ε + C * positiveCesaroMean R N := by
  have hsum (n : ℕ) : -(n : ℝ) * F n ≤ (n : ℝ) * ε +
      C * ∑ k ∈ Finset.range n, R (Nat.succPNat k) := by
    induction n with
    | zero => simp only [Nat.cast_zero, neg_zero, zero_mul, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, le_refl]
    | succ n ih =>
      have hs := hstep (Nat.succPNat n)
      change (((n + 1 : ℕ) : ℝ) - 1) * F (n + 1 - 1) - ((n + 1 : ℕ) : ℝ) * F (n + 1) ≤
        ε + C * R (Nat.succPNat n) at hs
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hs
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [ih, hs]
  have hN : 0 < (N.val : ℝ) := Nat.cast_pos.2 N.property
  have h := div_le_div_of_nonneg_right (hsum N.val) hN.le
  rw [positiveCesaroMean_eq_range]
  calc
    -F N.val = (-(N.val : ℝ) * F N.val) / (N.val : ℝ) := by field_simp
    _ ≤ ((N.val : ℝ) * ε + C * ∑ k ∈ Finset.range N.val, R (Nat.succPNat k)) / (N.val : ℝ) := h
    _ = _ := by field_simp

theorem limit_gap_le_secant_of_response
    (g : ℕ+ → ℝ → ℝ) (f : ℝ → ℝ) (R : ℕ+ → ℝ)
    (a m ε C c s t : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hst : s < t)
    (hconv : ∀ N, ConvexOn ℝ univ (g N))
    (hdiff : ∀ N, DifferentiableAt ℝ (g N) t)
    (hlim : ∀ r, Tendsto (fun N => g N r) atTop (𝓝 (f r)))
    (hresponse : ∀ N, c * R N ≤ m - deriv (g N) t)
    (hmean : ∀ N, -(g N t - a) ≤ ε + C * positiveCesaroMean R N) :
    -(f t - a) ≤ ε + (C / c) * (m - (f t - f s) / (t - s)) := by
  have hδ : 0 < t - s := sub_pos.2 hst
  have hfinite (N : ℕ+) : -(g N t - a) ≤ ε + (C / c) *
      (m - (positiveCesaroMean (fun n => g n t) N - positiveCesaroMean (fun n => g n s) N) / (t - s)) := by
    have hN : 0 < (N.val : ℝ) := Nat.cast_pos.2 N.property
    have hR (n : ℕ+) : R n ≤ (m - (g n t - g n s) / (t - s)) / c := by
      have hs := (hconv n).slope_le_deriv (mem_univ s) (mem_univ t) hst (hdiff n)
      have hs' : (g n t - g n s) / (t - s) ≤ deriv (g n) t :=
        (slope_def_field (g n) s t) ▸ hs
      apply (le_div_iff₀ hc).2
      rw [mul_comm]
      linarith only [hresponse n, hs']
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      (fun (n : ↥(Finset.Icc (1 : ℕ) N.val)) _ =>
        hR ⟨n.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp n.property).1⟩)
    have hcard : (Fintype.card ↥(Finset.Icc (1 : ℕ) N.val) : ℝ) = (N.val : ℝ) := by
      simp only [Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel]
    have halg := finite_mean_secant_defect
      (fun n : ↥(Finset.Icc (1 : ℕ) N.val) => g
        ⟨n.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp n.property).1⟩ t)
      (fun n : ↥(Finset.Icc (1 : ℕ) N.val) => g
        ⟨n.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp n.property).1⟩ s)
      m C c N.val (t - s) hcard hN.ne' hc.ne' hδ.ne'
    have hM : -(g N t - a) ≤ ε + (C / (N.val : ℝ)) *
        ∑ n : ↥(Finset.Icc (1 : ℕ) N.val),
          R ⟨n.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp n.property).1⟩ := by
      convert hmean N using 1
      unfold positiveCesaroMean
      ring
    exact hM.trans ((add_le_add (le_refl ε)
      (mul_le_mul_of_nonneg_left hsum (div_nonneg hC hN.le))).trans_eq (congrArg (ε + ·) halg))
  have hleft := ((hlim t).sub_const a).neg
  have hright := ((positiveCesaroMean_tendsto (hlim t)).sub
    (positiveCesaroMean_tendsto (hlim s))).div_const (t - s)
  have hr := ((tendsto_const_nhds (x := m)).sub hright).const_mul (C / c) |>.const_add ε
  exact le_of_tendsto_of_tendsto hleft hr (Eventually.of_forall hfinite)

theorem gap_le_deriv_of_secant (f : ℝ → ℝ) (t A ε K m : ℝ)
    (hf : DifferentiableAt ℝ f t)
    (h : ∀ s : ℝ, s < t → A ≤ ε + K * (m - (f t - f s) / (t - s))) :
    A ≤ ε + K * (m - deriv f t) := by
  have hq := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Iio t from lt_irrefl _)).mp
    (hf.hasDerivAt.hasDerivWithinAt (s := Iio t))
  have hq' : Tendsto (fun s : ℝ => (f t - f s) / (t - s)) (𝓝[<] t) (𝓝 (deriv f t)) := by
    apply hq.congr'
    exact Eventually.of_forall fun s => by
      simp only [slope_def_field]
      rw [← neg_sub (f s) (f t), ← neg_sub s t, neg_div_neg_eq]
  have hr := ((tendsto_const_nhds (x := m)).sub hq').const_mul K |>.const_add ε
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hr (by
    filter_upwards [(self_mem_nhdsWithin :
      ∀ᶠ s : ℝ in 𝓝[<] t, s ∈ Iio t)] with s hs
    exact h s hs)

theorem exists_unique_normalized_convex_right_slopes (f a : ℝ → ℝ)
    (hf : ConvexOn ℝ univ f) (ha : HasDerivAt a (deriv a 0) 0) :
    ∃! slopes : ℝ × ℝ,
      Tendsto (fun t : ℝ => (f t - f 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 slopes.1) ∧
      Tendsto (fun t : ℝ => ((f t - a t) - (f 0 - a 0)) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 slopes.2) ∧
      deriv a 0 - slopes.1 = -slopes.2 := by
  let r := derivWithin f (Ioi 0) 0
  have hfr : Tendsto (fun t : ℝ => (f t - f 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 r) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl _)).mp
      (hf.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp only [interior_univ, mem_univ]))
    have heq : slope f 0 = (fun t : ℝ => (f t - f 0) / t) := by
      funext t
      simp only [slope_def_field, sub_zero]
    rw [heq] at h
    exact h
  have har : Tendsto (fun t : ℝ => (a t - a 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 (deriv a 0)) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl _)).mp
      (ha.hasDerivWithinAt (s := Ioi 0))
    have heq : slope a 0 = (fun t : ℝ => (a t - a 0) / t) := by
      funext t
      simp only [slope_def_field, sub_zero]
    rw [heq] at h
    exact h
  have hFr : Tendsto (fun t : ℝ => ((f t - a t) - (f 0 - a 0)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (r - deriv a 0)) := by
    apply (hfr.sub har).congr'
    exact Eventually.of_forall fun t => by ring
  refine ⟨(r, r - deriv a 0), ⟨hfr, hFr, by dsimp only; ring⟩, ?_⟩
  intro other hother
  exact Prod.ext (tendsto_nhds_unique hother.1 hfr) (tendsto_nhds_unique hother.2.1 hFr)

theorem differentiable_and_deriv_eq_of_sub (f a : ℝ → ℝ) (t m : ℝ)
    (hf : DifferentiableAt ℝ (fun r => f r - a r) t) (ha : HasDerivAt a m t) :
    DifferentiableAt ℝ f t ∧ deriv f t = deriv (fun r => f r - a r) t + m := by
  have h : HasDerivAt f (deriv (fun r => f r - a r) t + m) t := by
    convert hf.hasDerivAt.add ha using 1
    funext r
    exact (sub_add_cancel (f r) (a r)).symm
  exact ⟨h.differentiableAt, h.deriv⟩

end
end LeanPractice.PathOverlap.Internal
