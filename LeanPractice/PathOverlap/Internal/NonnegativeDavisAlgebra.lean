module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! Elementary algebra for a pathwise maximal inequality on nonnegative paths.
The potential is the algebraic part of Beiglböck--Siorpaes (2015), (5.3).
The larger universal constant permits elementary square-root estimates.
-/

namespace LeanPractice.PathOverlap.Internal
public section

@[expose] noncomputable def nonnegativeDavisPotential (x m q : ℝ)
    (_hm : 0 < m) (_hq : 0 ≤ q) : ℝ :=
  Real.sqrt (m ^ 2 + q) - (m ^ 2 - x ^ 2) / (2 * Real.sqrt (m ^ 2 + q))

theorem nonnegativeDavisPotential_lower (x m q : ℝ) (hm : 0 < m) (hq : 0 ≤ q) :
    m / 2 ≤ nonnegativeDavisPotential x m q hm hq := by
  let s := Real.sqrt (m ^ 2 + q)
  have hs : 0 < s := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) hq)
  have hs2 : s ^ 2 = m ^ 2 + q := Real.sq_sqrt (by positivity)
  have hms : m ≤ s := (sq_le_sq₀ hm.le hs.le).mp (by nlinarith only [hs2, hq])
  have he : nonnegativeDavisPotential x m q hm hq = s / 2 + (q + x ^ 2) / (2 * s) := by
    change s - (m ^ 2 - x ^ 2) / (2 * s) = _
    field_simp
    nlinarith only [hs2]
  rw [he]
  have hh : 0 ≤ (q + x ^ 2) / (2 * s) :=
    div_nonneg (add_nonneg hq (sq_nonneg x)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs.le)
  linarith only [hms, hh]

theorem davis_root_difference_bounds (s u t v d : ℝ)
    (hs : 0 < s) (hsu : s ≤ u) (htv : t ≤ v) (hts : t ≤ s) (hvu : v ≤ u)
    (he : (u - s) * (u + s) = d ^ 2) (hf : (v - t) * (v + t) = d ^ 2) :
    u - s ≤ v - t ∧ d ^ 2 / (2 * u) ≤ v - t := by
  have hu : 0 < u := hs.trans_le hsu
  have hd : 0 ≤ v - t := sub_nonneg.mpr htv
  have hh := mul_le_mul_of_nonneg_left (add_le_add hvu hts) hd
  have hmain : (u - s) * (u + s) ≤ (v - t) * (u + s) := by
    rw [he, ← hf]
    exact hh
  have hfirst : u - s ≤ v - t := (mul_le_mul_iff_left₀ (add_pos hu hs)).mp hmain
  refine ⟨hfirst, (div_le_iff₀ (mul_pos (by norm_num) hu)).mpr ?_⟩
  rw [← hf]
  exact mul_le_mul_of_nonneg_left (by linarith only [hvu, hts, hsu]) hd

theorem davis_small_increment_root_bound (s t v d : ℝ) (hs : 0 < s)
    (ht : 0 ≤ t) (hv : 0 ≤ v) (hts : t ≤ s) (hd0 : 0 ≤ d) (hds : d ≤ s)
    (hv2 : v ^ 2 = t ^ 2 + d ^ 2) : d ^ 2 / s ≤ 3 * (v - t) := by
  have hvt : t ≤ v := (sq_le_sq₀ ht hv).mp (by nlinarith only [hv2, sq_nonneg d])
  have hd2 : d ^ 2 ≤ s ^ 2 := (sq_le_sq₀ hd0 hs.le).mpr hds
  have ht2 : t ^ 2 ≤ s ^ 2 := (sq_le_sq₀ ht hs.le).mpr hts
  have hvb : v ≤ 2 * s := (sq_le_sq₀ hv (by positivity)).mp (by nlinarith only [hv2, hd2, ht2, sq_nonneg s])
  apply (div_le_iff₀ hs).mpr
  have h := mul_le_mul_of_nonneg_left (show v + t ≤ 3 * s by linarith only [hvb, hts])
    (sub_nonneg.mpr hvt)
  nlinarith only [hv2, h]

theorem davis_large_increment_root_bound (t v d : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hd : t ≤ d) (hv2 : v ^ 2 = t ^ 2 + d ^ 2) : d ≤ 3 * (v - t) := by
  have hd0 : 0 ≤ d := ht.trans hd
  have hsq : (t + d / 3) ^ 2 ≤ v ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hd) hd0
    nlinarith only [hv2, h, sq_nonneg d]
  have h := (sq_le_sq₀ (show 0 ≤ t + d / 3 by positivity) hv).mp hsq
  linarith only [h]

theorem nonnegativeDavisPotential_step_nonrecord (x y m q : ℝ)
    (hm : 0 < m) (hq : 0 ≤ q) (hx0 : 0 ≤ x) (hxm : x ≤ m)
    (hy0 : 0 ≤ y) (hym : y ≤ m) :
    nonnegativeDavisPotential y m (q + (y - x) ^ 2) hm (add_nonneg hq (sq_nonneg _)) -
      nonnegativeDavisPotential x m q hm hq - x * (y - x) / Real.sqrt (m ^ 2 + q) ≤
        3 * (Real.sqrt (q + (y - x) ^ 2) - Real.sqrt q) := by
  let d := y - x
  let s := Real.sqrt (m ^ 2 + q)
  let u := Real.sqrt (m ^ 2 + (q + d ^ 2))
  let t := Real.sqrt q
  let v := Real.sqrt (q + d ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) hq)
  have hu : 0 < u := Real.sqrt_pos.mpr (by dsimp only [d]; positivity)
  have hs2 : s ^ 2 = m ^ 2 + q := Real.sq_sqrt (by positivity)
  have hu2 : u ^ 2 = m ^ 2 + (q + d ^ 2) := Real.sq_sqrt (by positivity)
  have ht2 : t ^ 2 = q := Real.sq_sqrt hq
  have hv2 : v ^ 2 = q + d ^ 2 := Real.sq_sqrt (by positivity)
  have hsu : s ≤ u := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg d])
  have htv : t ≤ v := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg d))
  have hts : t ≤ s := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg m))
  have hvu : v ≤ u := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg m))
  have hroots := davis_root_difference_bounds s u t v d hs hsu htv hts hvu
    (by nlinarith only [hu2, hs2]) (by nlinarith only [hv2, ht2])
  have habs : |d| ≤ m := abs_le.mpr ⟨by dsimp only [d]; linarith only [hy0, hxm],
    by dsimp only [d]; linarith only [hym, hx0]⟩
  have hd2 : d ^ 2 ≤ m ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg d) hm.le).mpr habs
    simpa only [sq_abs] using h
  have hyrel : y ^ 2 = x ^ 2 + 2 * x * d + d ^ 2 := by dsimp only [d]; ring
  have hss := mul_le_mul_of_nonneg_left hsu hs.le
  have hC : m ^ 2 - x ^ 2 - 2 * x * d ≤ 2 * s * u := by
    nlinarith only [hs2, hq, hd2, hyrel, sq_nonneg y, hss]
  have hfrac : (m ^ 2 - x ^ 2 - 2 * x * d) / (2 * s * u) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hC)
  have hprod := mul_le_mul_of_nonneg_left (add_le_add_left hfrac 1) (sub_nonneg.mpr hsu)
  have he : (u - (m ^ 2 - y ^ 2) / (2 * u)) -
      (s - (m ^ 2 - x ^ 2) / (2 * s)) - x * d / s =
        (u - s) * (1 + (m ^ 2 - x ^ 2 - 2 * x * d) / (2 * s * u)) + d ^ 2 / (2 * u) := by
    field_simp
    dsimp only [d]
    ring
  change (u - (m ^ 2 - y ^ 2) / (2 * u)) -
      (s - (m ^ 2 - x ^ 2) / (2 * s)) - x * d / s ≤ 3 * (v - t)
  rw [he]
  nlinarith only [hprod, hroots.1, hroots.2]

theorem nonnegativeDavisPotential_step_record (x y m q : ℝ)
    (hm : 0 < m) (hq : 0 ≤ q) (hx0 : 0 ≤ x) (hxm : x ≤ m) (hmy : m ≤ y) :
    nonnegativeDavisPotential y y (q + (y - x) ^ 2) (hm.trans_le hmy) (add_nonneg hq (sq_nonneg _)) -
      nonnegativeDavisPotential x m q hm hq - x * (y - x) / Real.sqrt (m ^ 2 + q) ≤
        12 * (Real.sqrt (q + (y - x) ^ 2) - Real.sqrt q) := by
  let d := y - x
  let s := Real.sqrt (m ^ 2 + q)
  let u := Real.sqrt (y ^ 2 + (q + d ^ 2))
  let t := Real.sqrt q
  let v := Real.sqrt (q + d ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) hq)
  have hs2 : s ^ 2 = m ^ 2 + q := Real.sq_sqrt (by positivity)
  have hy0 : 0 < y := hm.trans_le hmy
  have hu : 0 < u := Real.sqrt_pos.mpr (by dsimp only [d]; positivity)
  have hu2 : u ^ 2 = y ^ 2 + (q + d ^ 2) := Real.sq_sqrt (by positivity)
  have ht : 0 ≤ t := Real.sqrt_nonneg q
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = q := Real.sq_sqrt hq
  have hv2 : v ^ 2 = t ^ 2 + d ^ 2 := by
    rw [ht2]
    exact Real.sq_sqrt (by positivity)
  have hts : t ≤ s := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg m))
  have hd0 : 0 ≤ d := by dsimp only [d]; linarith only [hmy, hxm]
  have hyrel : y ^ 2 = x ^ 2 + 2 * x * d + d ^ 2 := by dsimp only [d]; ring
  have hF := nonnegativeDavisPotential_lower x m q hm hq
  have hF0 : 0 ≤ nonnegativeDavisPotential x m q hm hq := by linarith only [hF, hm]
  have hxd : 0 ≤ x * d / s := div_nonneg (mul_nonneg hx0 hd0) hs.le
  have hRu : u - nonnegativeDavisPotential x m q hm hq - x * d / s ≤ u := by
    linarith only [hF0, hxd]
  have hsmall : u - nonnegativeDavisPotential x m q hm hq - x * d / s ≤ d ^ 2 / s := by
    have htan : 2 * s * (u - s) ≤ u ^ 2 - s ^ 2 := by
      nlinarith only [sq_nonneg (u - s)]
    have hnum : 2 * s * (u - s) + m ^ 2 - x ^ 2 - 2 * x * d ≤ 2 * d ^ 2 := by
      nlinarith only [htan, hu2, hs2, hyrel]
    have he : u - nonnegativeDavisPotential x m q hm hq - x * d / s =
        (2 * s * (u - s) + m ^ 2 - x ^ 2 - 2 * x * d) / (2 * s) := by
      change u - (s - (m ^ 2 - x ^ 2) / (2 * s)) - x * d / s = _
      field_simp
      ring
    rw [he]
    calc
      _ ≤ (2 * d ^ 2) / (2 * s) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = _ := by field_simp
  have hnew : nonnegativeDavisPotential y y (q + d ^ 2) (hm.trans_le hmy)
      (add_nonneg hq (sq_nonneg d)) = u := by
    simp only [nonnegativeDavisPotential, sub_self, zero_div, sub_zero, u]
  change nonnegativeDavisPotential y y (q + d ^ 2) _ _ -
    nonnegativeDavisPotential x m q hm hq - x * d / s ≤ 12 * (v - t)
  rw [hnew]
  by_cases hds : d ≤ s
  · have h := davis_small_increment_root_bound s t v d hs ht hv hts hd0 hds hv2
    have hvt : 0 ≤ v - t := sub_nonneg.mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg d)))
    linarith only [hsmall, h, hvt]
  · have hsd : s ≤ d := le_of_lt (lt_of_not_ge hds)
    have hdsq : s ^ 2 ≤ d ^ 2 := (sq_le_sq₀ hs.le hd0).mpr hsd
    have hqd : q ≤ d ^ 2 := by nlinarith only [hs2, hdsq, sq_nonneg m]
    have hms : m ≤ s := (sq_le_sq₀ hm.le hs.le).mp (by nlinarith only [hs2, hq])
    have hyd : y ≤ 2 * d := by dsimp only [d] at hsd ⊢; linarith only [hsd, hxm, hms]
    have hy2 : y ^ 2 ≤ 4 * d ^ 2 := by
      have h := (sq_le_sq₀ hy0.le (show 0 ≤ 2 * d by positivity)).mpr hyd
      nlinarith only [h]
    have hu4 : u ≤ 4 * d := (sq_le_sq₀ hu.le (by positivity)).mp
      (by nlinarith only [hu2, hqd, hy2, sq_nonneg d])
    have h := davis_large_increment_root_bound t v d ht hv (hts.trans hsd) hv2
    linarith only [hRu, hu4, h]

theorem nonnegativeDavisPotential_step (x y m q : ℝ)
    (hm : 0 < m) (hq : 0 ≤ q) (hx0 : 0 ≤ x) (hxm : x ≤ m) (hy0 : 0 ≤ y) :
    nonnegativeDavisPotential y (max m y) (q + (y - x) ^ 2)
        (hm.trans_le (le_max_left _ _)) (add_nonneg hq (sq_nonneg _)) -
      nonnegativeDavisPotential x m q hm hq - x * (y - x) / Real.sqrt (m ^ 2 + q) ≤
        12 * (Real.sqrt (q + (y - x) ^ 2) - Real.sqrt q) := by
  by_cases hym : y ≤ m
  · have h := nonnegativeDavisPotential_step_nonrecord x y m q hm hq hx0 hxm hy0 hym
    have hvt : 0 ≤ Real.sqrt (q + (y - x) ^ 2) - Real.sqrt q :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    simp only [nonnegativeDavisPotential, max_eq_left hym] at h ⊢
    linarith only [h, hvt]
  · have hmy : m ≤ y := le_of_lt (lt_of_not_ge hym)
    simpa only [nonnegativeDavisPotential, max_eq_right hmy] using
      nonnegativeDavisPotential_step_record x y m q hm hq hx0 hxm hmy

@[expose] noncomputable def pathRunningAbsMaximum (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun k => |x k|)

@[expose] def pathQuadraticVariation (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  x 0 ^ 2 + ∑ k ∈ Finset.range n, (x (k + 1) - x k) ^ 2

theorem abs_le_pathRunningAbsMaximum (x : ℕ → ℝ) (n k : ℕ) (hk : k ≤ n) :
    |x k| ≤ pathRunningAbsMaximum x n :=
  Finset.le_sup' (fun k => |x k|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

theorem pathRunningAbsMaximum_zero (x : ℕ → ℝ) : pathRunningAbsMaximum x 0 = |x 0| := by
  simp only [pathRunningAbsMaximum, Nat.zero_add, Finset.range_one, Finset.sup'_singleton]

theorem pathRunningAbsMaximum_succ (x : ℕ → ℝ) (n : ℕ) :
    pathRunningAbsMaximum x (n + 1) = max (pathRunningAbsMaximum x n) |x (n + 1)| := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro k hk
    have hk' : k ≤ n + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    by_cases hkn : k ≤ n
    · exact (abs_le_pathRunningAbsMaximum x n k hkn).trans (le_max_left _ _)
    · have he : k = n + 1 := by omega
      rw [he]
      exact le_max_right _ _
  · apply max_le
    · apply Finset.sup'_le
      intro k hk
      exact abs_le_pathRunningAbsMaximum x (n + 1) k
        ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans (Nat.le_succ n))
    · exact abs_le_pathRunningAbsMaximum x (n + 1) (n + 1) le_rfl

theorem one_le_pathRunningAbsMaximum (x : ℕ → ℝ) (h0 : x 0 = 1) (n : ℕ) :
    1 ≤ pathRunningAbsMaximum x n := by
  have h := abs_le_pathRunningAbsMaximum x n 0 (Nat.zero_le n)
  rwa [h0, abs_one] at h

theorem pathQuadraticVariation_zero (x : ℕ → ℝ) : pathQuadraticVariation x 0 = x 0 ^ 2 := by
  simp only [pathQuadraticVariation, Finset.range_zero, Finset.sum_empty, add_zero]

theorem pathQuadraticVariation_succ (x : ℕ → ℝ) (n : ℕ) :
    pathQuadraticVariation x (n + 1) = pathQuadraticVariation x n + (x (n + 1) - x n) ^ 2 := by
  simp only [pathQuadraticVariation, Finset.sum_range_succ]
  ring

theorem pathQuadraticVariation_nonneg (x : ℕ → ℝ) (n : ℕ) :
    0 ≤ pathQuadraticVariation x n :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem path_davis_nonnegative (x : ℕ → ℝ) (N : ℕ) (h0 : x 0 = 1)
    (hx : ∀ k ≤ N, 0 ≤ x k) :
    pathRunningAbsMaximum x N ≤ 24 * Real.sqrt (pathQuadraticVariation x N) +
      2 * ∑ k ∈ Finset.range N,
        x k * (x (k + 1) - x k) /
          Real.sqrt (pathRunningAbsMaximum x k ^ 2 + pathQuadraticVariation x k) := by
  let m := pathRunningAbsMaximum x
  let q := pathQuadraticVariation x
  have hm (k : ℕ) : 0 < m k := lt_of_lt_of_le (by norm_num) (one_le_pathRunningAbsMaximum x h0 k)
  have hq (k : ℕ) : 0 ≤ q k := pathQuadraticVariation_nonneg x k
  let F := fun k => nonnegativeDavisPotential (x k) (m k) (q k) (hm k) (hq k)
  let a := fun k => x k * (x (k + 1) - x k) / Real.sqrt (m k ^ 2 + q k)
  have hstep (k : ℕ) (hk : k < N) :
      F (k + 1) - F k - a k ≤ 12 * (Real.sqrt (q (k + 1)) - Real.sqrt (q k)) := by
    have hxm : x k ≤ m k := (le_abs_self _).trans (abs_le_pathRunningAbsMaximum x k k le_rfl)
    have h := nonnegativeDavisPotential_step (x k) (x (k + 1)) (m k) (q k) (hm k) (hq k)
      (hx k hk.le) hxm (hx (k + 1) (Nat.succ_le_of_lt hk))
    simpa only [F, a, m, q, nonnegativeDavisPotential, pathRunningAbsMaximum_succ,
      pathQuadraticVariation_succ, abs_of_nonneg (hx (k + 1) (Nat.succ_le_of_lt hk))] using h
  have hsum := Finset.sum_le_sum (s := Finset.range N) (fun k hk => hstep k (Finset.mem_range.mp hk))
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub, ← Finset.mul_sum, Finset.sum_range_sub (fun k => Real.sqrt (q k)) N] at hsum
  have hlower : m N / 2 ≤ F N := nonnegativeDavisPotential_lower _ _ _ (hm N) (hq N)
  have hinit : F 0 ≤ 12 * Real.sqrt (q 0) := by
    change nonnegativeDavisPotential (x 0) (pathRunningAbsMaximum x 0) (pathQuadraticVariation x 0) _ _ ≤ _
    simp only [nonnegativeDavisPotential, q, pathRunningAbsMaximum_zero, pathQuadraticVariation_zero,
      h0, abs_one, one_pow, sub_self, zero_div, sub_zero, Real.sqrt_one, mul_one]
    norm_num only [one_add_one_eq_two]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  change m N ≤ 24 * Real.sqrt (q N) + 2 * ∑ k ∈ Finset.range N, a k
  linarith only [hsum, hlower, hinit]

theorem davis_sqrt_add_square_le (q d : ℝ) (hq : 0 ≤ q) :
    Real.sqrt (q + d ^ 2) ≤ Real.sqrt q + |d| := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg q) (abs_nonneg d), ?_⟩
  have hs := Real.sq_sqrt hq
  have hp := mul_nonneg (Real.sqrt_nonneg q) (abs_nonneg d)
  nlinarith only [hs, hp, sq_abs d]

theorem sqrt_pathQuadraticVariation_le (x : ℕ → ℝ) (n : ℕ) :
    Real.sqrt (pathQuadraticVariation x n) ≤
      |x 0| + ∑ k ∈ Finset.range n, |x (k + 1) - x k| := by
  induction n with
  | zero => simp only [pathQuadraticVariation_zero, Real.sqrt_sq_eq_abs, Finset.range_zero,
      Finset.sum_empty, add_zero, le_refl]
  | succ n ih =>
    rw [pathQuadraticVariation_succ, Finset.sum_range_succ]
    have h := davis_sqrt_add_square_le (pathQuadraticVariation x n) (x (n + 1) - x n)
      (pathQuadraticVariation_nonneg x n)
    linarith only [ih, h]

theorem path_davis_coefficient_abs_le (x : ℕ → ℝ) (h0 : x 0 = 1) (k : ℕ) :
    |x k / Real.sqrt (pathRunningAbsMaximum x k ^ 2 + pathQuadraticVariation x k)| ≤ 1 := by
  let m := pathRunningAbsMaximum x k
  let q := pathQuadraticVariation x k
  have hm : 0 < m := lt_of_lt_of_le (by norm_num) (one_le_pathRunningAbsMaximum x h0 k)
  have hq : 0 ≤ q := pathQuadraticVariation_nonneg x k
  have hs : 0 < Real.sqrt (m ^ 2 + q) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) hq)
  have hs2 := Real.sq_sqrt (show 0 ≤ m ^ 2 + q by positivity)
  have hms : m ≤ Real.sqrt (m ^ 2 + q) :=
    (sq_le_sq₀ hm.le hs.le).mp (by nlinarith only [hs2, hq])
  change |x k / Real.sqrt (m ^ 2 + q)| ≤ 1
  rw [abs_div, abs_of_nonneg hs.le]
  apply (div_le_iff₀ hs).mpr
  simpa only [one_mul] using (abs_le_pathRunningAbsMaximum x k k le_rfl).trans hms

end
end LeanPractice.PathOverlap.Internal
