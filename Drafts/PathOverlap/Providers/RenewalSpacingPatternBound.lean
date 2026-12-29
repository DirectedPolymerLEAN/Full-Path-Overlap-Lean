module

public import Drafts.PathOverlap.Providers.RenewalSpacingFinite
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Providers.RenewalGapLaw
open LeanPractice.PathOverlap.Internal
public section
variable (R : RenewalGapLaw)

theorem noHit_add (n m : ℕ) (f : ℕ → ℝ) (a : ℕ) :
    R.noHit (n + m) f a = R.noHit n (R.noHit m f) a := by
  unfold noHit
  rw [Nat.add_assoc]
  field_simp [(R.tail_pos a).ne', (R.tail_pos (a + n)).ne']

theorem noHit_one_le_one (n a : ℕ) : R.noHit n (fun _ => 1) a ≤ 1 := by
  simp only [noHit, mul_one]
  apply (div_le_one (R.tail_pos a)).mpr
  exact renewalGapTail_antitone R.weight (fun n hn => (R.positive n hn).le) R.summable (by omega)

theorem patternEvolution_insert_past (L : ℕ+) (I : Finset ℕ+) (j : ℕ+) (b n : ℕ)
    (hj : j.val ≤ b) : R.patternEvolution L (insert j I) b n = R.patternEvolution L I b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have hne : (Nat.succPNat b) ≠ j := by
      intro he
      have hh := congrArg (fun z : ℕ+ => z.val) he
      change b + 1 = j.val at hh
      omega
    funext a
    simp only [patternEvolution, Finset.mem_insert, hne, false_or]
    rw [ih (b + 1) (by omega)]

theorem patternEvolution_skip (L : ℕ+) (I : Finset ℕ+) (b k n : ℕ)
    (h : ∀ r, r < k → (Nat.succPNat (b + r)) ∉ I) :
    R.patternEvolution L I b (k + n) =
      R.noHit (k * L.val) (R.patternEvolution L I (b + k) n) := by
  induction k generalizing b with
  | zero =>
    funext a
    simp only [Nat.zero_add, Nat.zero_mul, Nat.add_zero, R.noHit_zero]
  | succ k ih =>
    have h0 : (Nat.succPNat b) ∉ I := by
      simpa only [Nat.add_zero] using h 0 (by omega)
    have hnext : ∀ r, r < k → (Nat.succPNat ((b + 1) + r)) ∉ I := by
      intro r hr
      have he : (Nat.succPNat ((b + 1) + r)) = Nat.succPNat (b + (r + 1)) :=
        PNat.coe_injective (by change (b + 1) + r + 1 = b + (r + 1) + 1; omega)
      rw [he]
      exact h (r + 1) (by omega)
    funext a
    rw [show (k + 1) + n = (k + n) + 1 by omega, patternEvolution, ite_eq_right h0,
      ih (b + 1) hnext, ← R.noHit_add]
    rw [show L.val + k * L.val = (k + 1) * L.val by ring,
      show b + 1 + k = b + (k + 1) by omega]

theorem patternEvolution_empty (L : ℕ+) (b n a : ℕ) :
    R.patternEvolution L ∅ b n a = R.noHit (n * L.val) (fun _ => 1) a := by
  have he := R.patternEvolution_skip L ∅ b n 0 (fun _ _ => Finset.notMem_empty _)
  rw [Nat.add_zero] at he
  exact congrFun he a

/-- The explicit predecessor product, with a possible earlier occupied block b. -/
@[expose] noncomputable def spacingProduct (C : ℝ) (b : ℕ) (I : Finset ℕ+) : ℝ :=
  C ^ I.card * ∏ j ∈ I,
    (((j.val - max b ((I.filter (fun i => i < j)).sup (fun i => i.val)) : ℕ) : ℝ) ^ (-(7 / 5 : ℝ)))

theorem spacingProduct_nonneg (C : ℝ) (hC : 0 ≤ C) (b : ℕ) (I : Finset ℕ+) :
    0 ≤ spacingProduct C b I :=
  mul_nonneg (pow_nonneg hC _) (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem spacingProduct_empty (C : ℝ) (b : ℕ) : spacingProduct C b ∅ = 1 := by
  simp only [spacingProduct, Finset.card_empty, pow_zero, Finset.prod_empty, mul_one]

theorem spacingProduct_insert_min (C : ℝ) (b : ℕ) (j : ℕ+) (J : Finset ℕ+)
    (hb : b < j.val) (hj : ∀ x ∈ J, j < x) :
    spacingProduct C b (insert j J) =
      C * ((j.val - b : ℕ) : ℝ) ^ (-(7 / 5 : ℝ)) * spacingProduct C j.val J := by
  have hjJ : j ∉ J := fun h => (lt_irrefl j) (hj j h)
  have hfilter : (insert j J).filter (fun i => i < j) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | hx) hlt
    · exact lt_irrefl _ hlt
    · exact not_lt_of_gt (hj x hx) hlt
  have hpred (x : ℕ+) (hx : x ∈ J) :
      max b (((insert j J).filter (fun i => i < x)).sup (fun i => i.val)) =
        max j.val ((J.filter (fun i => i < x)).sup (fun i => i.val)) := by
    rw [Finset.filter_insert, ite_eq_left (hj x hx), Finset.sup_insert, ← max_assoc,
      max_eq_right hb.le]
  unfold spacingProduct
  rw [Finset.card_insert_of_notMem hjJ, pow_succ, Finset.prod_insert hjJ,
    hfilter, Finset.sup_empty, bot_eq_zero, max_eq_left (Nat.zero_le b)]
  rw [Finset.prod_congr rfl (fun x hx => by rw [hpred x hx])]
  ring

/-- Successive conditional row estimates multiply, without independent coarse gaps. -/
theorem pattern_spacing_bound (L : ℕ+) (C : ℝ) (hC : 0 < C)
    (hrow : ∀ a g : ℕ, a < L.val → 0 < g →
      (∑ r ∈ Finset.range L.val, R.weight (a + (g - 1) * L.val + r + 1)) / R.tail a ≤
        C * (g : ℝ) ^ (-(7 / 5 : ℝ))) (I : Finset ℕ+) :
    ∀ b n a : ℕ, (∀ j ∈ I, b < j.val ∧ j.val ≤ b + n) → a < L.val →
      R.patternEvolution L I b n a ≤ spacingProduct C b I := by
  refine Finset.induction_on_min I ?_ ?_
  · intro b n a _ _
    rw [R.patternEvolution_empty, spacingProduct_empty]
    exact R.noHit_one_le_one _ _
  · intro j J hj ih b n a hI ha
    have hjb := (hI j (Finset.mem_insert_self j J)).1
    have hjn := (hI j (Finset.mem_insert_self j J)).2
    let g := j.val - b
    let k := g - 1
    let p := n - g
    have hg : 0 < g := by dsimp only [g]; omega
    have hgn : g ≤ n := by dsimp only [g]; omega
    have hbj : b + g = j.val := by dsimp only [g]; omega
    have hnk : n = k + (p + 1) := by dsimp only [k, p]; omega
    have hbk : b + k + 1 = j.val := by dsimp only [k]; omega
    have htag : (Nat.succPNat (b + k)) = j := PNat.coe_injective hbk
    have hnone : ∀ r, r < k → (Nat.succPNat (b + r)) ∉ insert j J := by
      intro r hr hm
      rcases Finset.mem_insert.mp hm with he | hm
      · have he' := congrArg (fun z : ℕ+ => z.val) he
        change b + r + 1 = j.val at he'
        omega
      · have hmin := hj _ hm
        change j.val < b + r + 1 at hmin
        omega
    have hform : R.patternEvolution L (insert j J) b n =
        R.noHit (k * L.val) (R.hit L.val (R.patternEvolution L J j.val p)) := by
      rw [hnk, R.patternEvolution_skip L (insert j J) b k (p + 1) hnone]
      simp only [patternEvolution, htag, Finset.mem_insert_self, ite_true]
      rw [hbk, R.patternEvolution_insert_past L J j j.val p le_rfl]
    have hJ : ∀ x ∈ J, j.val < x.val ∧ x.val ≤ j.val + p := by
      intro x hx
      have hx' := (hI x (Finset.mem_insert_of_mem hx)).2
      have hjx := hj x hx
      change j.val < x.val at hjx
      exact ⟨hjx, by dsimp only [p]; omega⟩
    let M := spacingProduct C j.val J
    have hM : 0 ≤ M := spacingProduct_nonneg C hC.le _ _
    have hrest : ∀ z, z < L.val → R.patternEvolution L J j.val p z ≤ M :=
      fun z hz => ih j.val p z hJ hz
    have hmass := hrow a g ha hg
    rw [congrFun hform a]
    calc
      _ ≤ M * ((∑ r ∈ Finset.range L.val, R.weight (a + k * L.val + r + 1)) / R.tail a) :=
        R.noHit_hit_bounded L.val (k * L.val) a (R.patternEvolution L J j.val p) M hrest
      _ ≤ M * (C * (g : ℝ) ^ (-(7 / 5 : ℝ))) := mul_le_mul_of_nonneg_left hmass hM
      _ = spacingProduct C b (insert j J) := by
        rw [spacingProduct_insert_min C b j J hjb hj]
        change M * (C * ((j.val - b : ℕ) : ℝ) ^ (-(7 / 5 : ℝ))) =
          C * ((j.val - b : ℕ) : ℝ) ^ (-(7 / 5 : ℝ)) * M
        ring

end
end LeanPractice.PathOverlap.Providers.RenewalGapLaw
