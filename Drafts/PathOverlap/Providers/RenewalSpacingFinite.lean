module

public import Drafts.PathOverlap.Providers.RenewalSpacingKernelBounds
public import Drafts.PathOverlap.Providers.WalkPinningRenewalBlockProbabilityBounds
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal
public section

/-- Ordinary support data for a strictly positive, normalized positive-gap law. -/
structure RenewalGapLaw where
  weight : ℕ → ℝ
  positive : ∀ n, 0 < n → 0 < weight n
  summable : Summable (fun n : ℕ => weight (n + 1))
  mass_one : renewalGapTail weight 0 = 1

namespace RenewalGapLaw
variable (R : RenewalGapLaw)

@[expose] noncomputable def tail (a : ℕ) : ℝ := renewalGapTail R.weight a

theorem tail_pos (a : ℕ) : 0 < R.tail a :=
  renewalGapTail_pos R.weight R.positive R.summable a

theorem tail_step (a : ℕ) : R.tail a = R.weight (a + 1) + R.tail (a + 1) :=
  renewalGapTail_step R.weight R.summable a

theorem tail_zero : R.tail 0 = 1 := R.mass_one

@[expose] noncomputable def ageStep (f : ℕ → ℝ) (a : ℕ) : ℝ :=
  R.weight (a + 1) / R.tail a * f 0 + R.tail (a + 1) / R.tail a * f (a + 1)

@[expose] noncomputable def evolution (R : RenewalGapLaw) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, a => f a
  | n + 1, f, a => R.ageStep (evolution R n f) a

@[expose] noncomputable def noHit (n : ℕ) (f : ℕ → ℝ) (a : ℕ) : ℝ :=
  R.tail (a + n) / R.tail a * f (a + n)

/-- At least one renewal in n steps, resolved by whether its first step renews. -/
@[expose] noncomputable def hit (R : RenewalGapLaw) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, _, _ => 0
  | n + 1, f, a => R.weight (a + 1) / R.tail a * R.evolution n f 0 +
      R.tail (a + 1) / R.tail a * hit R n f (a + 1)

theorem ageStep_one (a : ℕ) : R.ageStep (fun _ => 1) a = 1 := by
  unfold ageStep
  rw [mul_one, mul_one, ← add_div, ← R.tail_step a, div_self (R.tail_pos a).ne']

theorem evolution_one (n a : ℕ) : R.evolution n (fun _ => 1) a = 1 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [evolution, ageStep, ih, mul_one, ← add_div, ← R.tail_step,
      div_self (R.tail_pos _).ne']

theorem ageStep_mono {f g : ℕ → ℝ} (h : ∀ a, f a ≤ g a) (a : ℕ) :
    R.ageStep f a ≤ R.ageStep g a := by
  unfold ageStep
  exact add_le_add
    (mul_le_mul_of_nonneg_left (h 0) (div_nonneg (R.positive _ (by omega)).le (R.tail_pos _).le))
    (mul_le_mul_of_nonneg_left (h _) (div_nonneg (R.tail_pos _).le (R.tail_pos _).le))

theorem evolution_nonneg (n : ℕ) {f : ℕ → ℝ} (hf : ∀ a, 0 ≤ f a) (a : ℕ) :
    0 ≤ R.evolution n f a := by
  induction n generalizing a with
  | zero => exact hf a
  | succ n ih =>
    exact add_nonneg
      (mul_nonneg (div_nonneg (R.positive _ (by omega)).le (R.tail_pos _).le) (ih 0))
      (mul_nonneg (div_nonneg (R.tail_pos _).le (R.tail_pos _).le) (ih _))

theorem evolution_bounded (n : ℕ) (f : ℕ → ℝ) (M : ℝ) (a : ℕ)
    (hf : ∀ b, b ≤ a + n → f b ≤ M) : R.evolution n f a ≤ M := by
  induction n generalizing a with
  | zero => exact hf a (by omega)
  | succ n ih =>
    have h0 : R.evolution n f 0 ≤ M := ih 0 (fun b hb => hf b (by omega))
    have h1 : R.evolution n f (a + 1) ≤ M := ih (a + 1) (fun b hb => hf b (by omega))
    change R.weight (a + 1) / R.tail a * R.evolution n f 0 +
      R.tail (a + 1) / R.tail a * R.evolution n f (a + 1) ≤ M
    calc
      _ ≤ R.weight (a + 1) / R.tail a * M + R.tail (a + 1) / R.tail a * M :=
        add_le_add
          (mul_le_mul_of_nonneg_left h0 (div_nonneg (R.positive _ (by omega)).le (R.tail_pos _).le))
          (mul_le_mul_of_nonneg_left h1 (div_nonneg (R.tail_pos _).le (R.tail_pos _).le))
      _ = M := by rw [← add_mul, ← add_div, ← R.tail_step, div_self (R.tail_pos _).ne', one_mul]

theorem noHit_zero (f : ℕ → ℝ) (a : ℕ) : R.noHit 0 f a = f a := by
  simp only [noHit, Nat.add_zero, div_self (R.tail_pos _).ne', one_mul]

theorem noHit_succ (n : ℕ) (f : ℕ → ℝ) (a : ℕ) :
    R.noHit (n + 1) f a = R.tail (a + 1) / R.tail a * R.noHit n f (a + 1) := by
  unfold noHit
  rw [show a + (n + 1) = a + 1 + n by omega]
  field_simp [(R.tail_pos a).ne', (R.tail_pos (a + 1)).ne']

theorem evolution_eq_noHit_add_hit (n : ℕ) (f : ℕ → ℝ) (a : ℕ) :
    R.evolution n f a = R.noHit n f a + R.hit n f a := by
  induction n generalizing a with
  | zero => rw [evolution, hit, add_zero, R.noHit_zero]
  | succ n ih =>
    rw [evolution, ageStep, hit, R.noHit_succ, ih (a + 1)]
    ring

theorem hit_nonneg (n : ℕ) {f : ℕ → ℝ} (hf : ∀ a, 0 ≤ f a) (a : ℕ) :
    0 ≤ R.hit n f a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    exact add_nonneg
      (mul_nonneg (div_nonneg (R.positive _ (by omega)).le (R.tail_pos _).le) (R.evolution_nonneg _ hf _))
      (mul_nonneg (div_nonneg (R.tail_pos _).le (R.tail_pos _).le) (ih _))

theorem hit_bounded (n : ℕ) (f : ℕ → ℝ) (M : ℝ)
    (hf : ∀ b, b < n → f b ≤ M) (a : ℕ) :
    R.hit n f a ≤ M * R.hit n (fun _ => 1) a := by
  induction n generalizing a with
  | zero => simp only [hit, mul_zero, le_refl]
  | succ n ih =>
    have h0 := R.evolution_bounded n f M 0 (fun b hb => hf b (by omega))
    have h1 := ih (fun b hb => hf b (by omega)) (a + 1)
    simp only [hit, R.evolution_one]
    calc
      _ ≤ R.weight (a + 1) / R.tail a * M +
          R.tail (a + 1) / R.tail a * (M * R.hit n (fun _ => 1) (a + 1)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left h0 (div_nonneg (R.positive _ (by omega)).le (R.tail_pos _).le))
          (mul_le_mul_of_nonneg_left h1 (div_nonneg (R.tail_pos _).le (R.tail_pos _).le))
      _ = _ := by ring

theorem hit_one (n a : ℕ) :
    R.hit n (fun _ => 1) a =
      (∑ r ∈ Finset.range n, R.weight (a + r + 1)) / R.tail a := by
  have he := R.evolution_eq_noHit_add_hit n (fun _ => 1) a
  rw [R.evolution_one, noHit, mul_one] at he
  have ht := renewalGapTail_split R.weight R.summable a n
  change R.tail a = _ + R.tail (a + n) at ht
  apply (eq_div_iff (R.tail_pos a).ne').mpr
  have hmul := congrArg (fun x : ℝ => x * R.tail a) he
  rw [add_mul, div_mul_cancel₀ _ (R.tail_pos a).ne', one_mul] at hmul
  linarith only [hmul, ht]

theorem noHit_hit_bounded (L t a : ℕ) (f : ℕ → ℝ) (M : ℝ)
    (hf : ∀ b, b < L → f b ≤ M) :
    R.noHit t (R.hit L f) a ≤
      M * ((∑ r ∈ Finset.range L, R.weight (a + t + r + 1)) / R.tail a) := by
  unfold noHit
  have h := mul_le_mul_of_nonneg_left (R.hit_bounded L f M hf (a + t))
    (div_nonneg (R.tail_pos (a + t)).le (R.tail_pos a).le)
  rw [R.hit_one] at h
  calc
    _ ≤ R.tail (a + t) / R.tail a *
        (M * ((∑ r ∈ Finset.range L, R.weight (a + t + r + 1)) / R.tail (a + t))) := h
    _ = _ := by field_simp [(R.tail_pos a).ne', (R.tail_pos (a + t)).ne']

/-- The one-based physical block containing a positive manuscript time. -/
@[expose] def physicalBlock (L : ℕ+) (t : ℕ) : ℕ+ :=
  Nat.succPNat ((t - 1) / L.val)

@[expose] noncomputable def taggedStep (j : ℕ+) (f : Finset ℕ+ → ℕ → ℝ)
    (J : Finset ℕ+) (a : ℕ) : ℝ :=
  R.weight (a + 1) / R.tail a * f (insert j J) 0 +
    R.tail (a + 1) / R.tail a * f J (a + 1)

@[expose] noncomputable def taggedEvolution (R : RenewalGapLaw) (j : ℕ+) :
    ℕ → (Finset ℕ+ → ℕ → ℝ) → Finset ℕ+ → ℕ → ℝ
  | 0, f, J, a => f J a
  | n + 1, f, J, a => R.taggedStep j (taggedEvolution R j n f) J a

@[expose] noncomputable def timeEvolution (R : RenewalGapLaw) (L : ℕ+) :
    ℕ → ℕ → (Finset ℕ+ → ℕ → ℝ) → Finset ℕ+ → ℕ → ℝ
  | _, 0, f, J, a => f J a
  | t, n + 1, f, J, a => R.taggedStep (physicalBlock L (t + 1))
      (timeEvolution R L (t + 1) n f) J a

/-- Terminal insertion with an arbitrary observable of the selected-time set. -/
theorem terminal_chain_sum {N n : ℕ} (K : ℕ → ℝ) (hn : 0 < n) (hnN : n ≤ N)
    (F : Finset ↥(Finset.Icc (1 : ℕ) N) → ℝ) :
    (∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
      if A.sup (fun j => j.val) = n then renewalChainWeight K A * F A else 0) =
    ∑ B : Finset ↥(Finset.Icc (1 : ℕ) N),
      if B.sup (fun j => j.val) < n then
        K (n - B.sup (fun j => j.val)) * renewalChainWeight K B *
          F (insert ⟨n, Finset.mem_Icc.mpr ⟨hn, hnN⟩⟩ B) else 0 := by
  let k : ↥(Finset.Icc (1 : ℕ) N) := ⟨n, Finset.mem_Icc.mpr ⟨hn, hnN⟩⟩
  have he : (∑ A ∈ (Finset.univ : Finset (Finset ↥(Finset.Icc (1 : ℕ) N))).filter
        (fun A => A.sup (fun j => j.val) = n), renewalChainWeight K A * F A) =
      ∑ B ∈ (Finset.univ : Finset (Finset ↥(Finset.Icc (1 : ℕ) N))).filter
        (fun B => B.sup (fun j => j.val) < n),
        K (n - B.sup (fun j => j.val)) * renewalChainWeight K B * F (insert k B) := by
    apply Finset.sum_bij (fun A _ => A.erase k)
    · intro A hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        sup_erase_selected_time_lt k A (Finset.mem_filter.mp hA).2⟩
    · intro A hA B hB he
      have hka := mem_of_sup_selected_times_eq k A (Finset.mem_filter.mp hA).2
      have hkb := mem_of_sup_selected_times_eq k B (Finset.mem_filter.mp hB).2
      calc
        A = insert k (A.erase k) := (Finset.insert_erase hka).symm
        _ = insert k (B.erase k) := congrArg (insert k) he
        _ = B := Finset.insert_erase hkb
    · intro B hB
      have hsup : B.sup (fun j => j.val) < n := (Finset.mem_filter.mp hB).2
      have hk : k ∉ B := by
        intro hk
        have he : n ≤ B.sup (fun j => j.val) := Finset.le_sup (f := fun j => j.val) hk
        omega
      refine ⟨insert k B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.erase_insert hk⟩
      rw [Finset.sup_insert]
      exact max_eq_left hsup.le
    · intro A hA
      have hsup : A.sup (fun j => j.val) = n := (Finset.mem_filter.mp hA).2
      have hka := mem_of_sup_selected_times_eq k A hsup
      have herase := sup_erase_selected_time_lt k A hsup
      rw [← Finset.insert_erase hka, renewalChainWeight_insert_largest K (A.erase k) k
        (fun j hj => lt_of_le_of_lt (Finset.le_sup (f := fun j => j.val) hj) herase)]
      rw [Finset.erase_insert (Finset.notMem_erase k A)]
  simpa only [Finset.sum_filter] using he

/-- The finite history law on the original fixed physical-time carrier. -/
@[expose] noncomputable def prefixEval {N : ℕ} (L : ℕ+) (n : ℕ)
    (f : Finset ℕ+ → ℕ → ℝ) : ℝ :=
  ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
    if A.sup (fun j => j.val) ≤ n then
      renewalChainWeight R.weight A * R.tail (n - A.sup (fun j => j.val)) *
        f (walkPinningVisitedBlocks L A) (n - A.sup (fun j => j.val)) else 0

theorem prefixEval_zero {N : ℕ} (L : ℕ+) (f : Finset ℕ+ → ℕ → ℝ) :
    R.prefixEval (N := N) L 0 f = f ∅ 0 := by
  unfold prefixEval
  simp_rw [Nat.le_zero, sup_selected_times_eq_zero_iff]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, renewalChainWeight_empty,
    Finset.sup_empty, bot_eq_zero, Nat.sub_zero, R.tail_zero, one_mul,
    walkPinningVisitedBlocks_empty]

theorem prefixEval_succ {N n : ℕ} (L : ℕ+) (hn : n + 1 ≤ N)
    (f : Finset ℕ+ → ℕ → ℝ) :
    R.prefixEval (N := N) L (n + 1) f =
      R.prefixEval (N := N) L n (R.taggedStep (physicalBlock L (n + 1)) f) := by
  let F (A : Finset ↥(Finset.Icc (1 : ℕ) N)) : ℝ :=
    R.tail (n + 1 - A.sup (fun j => j.val)) *
      f (walkPinningVisitedBlocks L A) (n + 1 - A.sup (fun j => j.val))
  have hsplit (A : Finset ↥(Finset.Icc (1 : ℕ) N)) :
      (if A.sup (fun j => j.val) ≤ n + 1 then renewalChainWeight R.weight A * F A else 0) =
      (if A.sup (fun j => j.val) ≤ n then renewalChainWeight R.weight A * F A else 0) +
      (if A.sup (fun j => j.val) = n + 1 then renewalChainWeight R.weight A * F A else 0) := by
    by_cases h : A.sup (fun j => j.val) ≤ n
    · have h1 : A.sup (fun j => j.val) ≤ n + 1 := by omega
      have h2 : A.sup (fun j => j.val) ≠ n + 1 := by omega
      simp only [h, h1, h2, ite_true, ite_false, add_zero]
    · by_cases he : A.sup (fun j => j.val) = n + 1
      · have h1 : A.sup (fun j => j.val) ≤ n + 1 := he.le
        rw [ite_eq_left h1, ite_eq_right h, ite_eq_left he, zero_add]
      · have h1 : ¬ A.sup (fun j => j.val) ≤ n + 1 := by omega
        simp only [h, he, h1, ite_false, zero_add]
  have he : R.prefixEval (N := N) L (n + 1) f =
      (∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
        if A.sup (fun j => j.val) ≤ n then renewalChainWeight R.weight A * F A else 0) +
      ∑ B : Finset ↥(Finset.Icc (1 : ℕ) N),
        if B.sup (fun j => j.val) < n + 1 then
          R.weight (n + 1 - B.sup (fun j => j.val)) * renewalChainWeight R.weight B *
            F (insert ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, hn⟩⟩ B) else 0 := by
    unfold prefixEval
    simp only [mul_assoc]
    change (∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
      if A.sup (fun j => j.val) ≤ n + 1 then renewalChainWeight R.weight A * F A else 0) = _
    rw [Finset.sum_congr rfl (fun A _ => hsplit A), Finset.sum_add_distrib,
      terminal_chain_sum R.weight (by omega) hn F]
    simp only [mul_assoc]
  rw [he, ← Finset.sum_add_distrib]
  unfold prefixEval
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : A.sup (fun j => j.val) ≤ n
  · have hA' : A.sup (fun j => j.val) < n + 1 := by omega
    simp only [hA, hA', ite_true]
    have hplus : n + 1 - A.sup (fun j => j.val) = (n - A.sup (fun j => j.val)) + 1 := by omega
    have hsup : (insert (⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, hn⟩⟩ : ↥(Finset.Icc (1 : ℕ) N)) A).sup
        (fun j => j.val) = n + 1 := by
      rw [Finset.sup_insert]
      change max (n + 1) (A.sup (fun j => j.val)) = n + 1
      exact max_eq_left (by omega)
    dsimp only [F]
    rw [hsup, Nat.sub_self, R.tail_zero, one_mul, walkPinningVisitedBlocks_insert, hplus]
    have hb : (⟨(n + 1 - 1) / L.val + 1, Nat.succ_pos _⟩ : ℕ+) = physicalBlock L (n + 1) := rfl
    rw [hb]
    unfold taggedStep
    field_simp [(R.tail_pos (n - A.sup (fun j => j.val))).ne']
    ring_nf
    congr 2
  · have hA' : ¬ A.sup (fun j => j.val) < n + 1 := by omega
    simp only [hA, hA', ite_false, zero_add]

theorem taggedEvolution_after_insert (j : ℕ+) (n : ℕ) (f : Finset ℕ+ → ℕ → ℝ)
    (J : Finset ℕ+) (a : ℕ) :
    R.taggedEvolution j n f (insert j J) a = R.evolution n (f (insert j J)) a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [taggedEvolution, taggedStep, Finset.insert_idem, ih, evolution, ageStep]

theorem taggedEvolution_split (j : ℕ+) (n : ℕ) (f : Finset ℕ+ → ℕ → ℝ)
    (J : Finset ℕ+) (a : ℕ) :
    R.taggedEvolution j n f J a =
      R.noHit n (f J) a + R.hit n (f (insert j J)) a := by
  induction n generalizing a with
  | zero => rw [taggedEvolution, hit, add_zero, R.noHit_zero]
  | succ n ih =>
    rw [taggedEvolution, taggedStep, R.taggedEvolution_after_insert, ih,
      R.noHit_succ, hit]
    ring

theorem timeEvolution_add (L : ℕ+) (t n m : ℕ) (f : Finset ℕ+ → ℕ → ℝ) :
    R.timeEvolution L t (n + m) f =
      R.timeEvolution L t n (R.timeEvolution L (t + n) m f) := by
  induction n generalizing t with
  | zero => simp only [Nat.zero_add, Nat.add_zero, timeEvolution]
  | succ n ih =>
    funext J a
    simp only [Nat.succ_add, timeEvolution, ih]
    rw [show (t + n).succ = t + (n + 1) by omega]

theorem timeEvolution_last (L : ℕ+) (t n : ℕ) (f : Finset ℕ+ → ℕ → ℝ) :
    R.timeEvolution L t (n + 1) f =
      R.timeEvolution L t n (R.taggedStep (physicalBlock L (t + n + 1)) f) := by
  rw [R.timeEvolution_add]
  simp only [timeEvolution]

theorem prefixEval_eq_timeEvolution {N n : ℕ} (L : ℕ+) (hn : n ≤ N)
    (f : Finset ℕ+ → ℕ → ℝ) :
    R.prefixEval (N := N) L n f = R.timeEvolution L 0 n f ∅ 0 := by
  induction n generalizing f with
  | zero => exact R.prefixEval_zero L f
  | succ n ih =>
    rw [R.prefixEval_succ L hn, ih (by omega), R.timeEvolution_last]
    simp only [Nat.zero_add]

theorem physicalBlock_in_block (L : ℕ+) (b r : ℕ) (hr : r < L.val) :
    physicalBlock L (b * L.val + r + 1) = Nat.succPNat b := by
  apply PNat.coe_injective
  change (b * L.val + r) / L.val + 1 = b + 1
  have hL : 0 < L.val := L.property
  rw [Nat.mul_comm b L.val, Nat.mul_add_div hL, Nat.div_eq_of_lt hr, Nat.add_zero]

theorem timeEvolution_constant_tag (L : ℕ+) (t n : ℕ) (j : ℕ+)
    (h : ∀ r, r < n → physicalBlock L (t + r + 1) = j)
    (f : Finset ℕ+ → ℕ → ℝ) :
    R.timeEvolution L t n f = R.taggedEvolution j n f := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    funext J a
    rw [timeEvolution, taggedEvolution, show physicalBlock L (t + 1) = j by
      simpa only [Nat.add_zero] using h 0 (by omega)]
    rw [ih (t + 1) (fun r hr => by
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h (r + 1) (by omega))]

theorem timeEvolution_whole_block (L : ℕ+) (b : ℕ) (f : Finset ℕ+ → ℕ → ℝ) :
    R.timeEvolution L (b * L.val) L.val f =
      R.taggedEvolution (Nat.succPNat b) L.val f :=
  R.timeEvolution_constant_tag L _ _ _ (fun r hr => physicalBlock_in_block L b r hr) f

theorem timeEvolution_block_succ (L : ℕ+) (b n : ℕ) (f : Finset ℕ+ → ℕ → ℝ) :
    R.timeEvolution L (b * L.val) ((n + 1) * L.val) f =
      R.taggedEvolution (Nat.succPNat b) L.val
        (R.timeEvolution L ((b + 1) * L.val) (n * L.val) f) := by
  rw [show (n + 1) * L.val = L.val + n * L.val by ring, R.timeEvolution_add,
    R.timeEvolution_whole_block]
  rw [show b * L.val + L.val = (b + 1) * L.val by ring]

theorem noHit_zero_function (n a : ℕ) : R.noHit n (fun _ => 0) a = 0 := by
  simp only [noHit, mul_zero]

theorem evolution_zero_function (n a : ℕ) : R.evolution n (fun _ => 0) a = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [evolution, ageStep, ih, mul_zero, add_zero]

theorem hit_zero_function (n a : ℕ) : R.hit n (fun _ => 0) a = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [hit, R.evolution_zero_function, ih, mul_zero, add_zero]

/-- The scalar operator for a fixed finite pattern of occupied manuscript blocks. -/
@[expose] noncomputable def patternEvolution (R : RenewalGapLaw) (L : ℕ+) (I : Finset ℕ+) :
    ℕ → ℕ → ℕ → ℝ
  | _, 0, _ => 1
  | b, n + 1, a => if Nat.succPNat b ∈ I then
      R.hit L.val (patternEvolution R L I (b + 1) n) a else
      R.noHit L.val (patternEvolution R L I (b + 1) n) a

/-- Exact indicators for appending a single new block to an earlier visited set. -/
theorem pattern_prefix_indicators (I J : Finset ℕ+) (b : ℕ)
    (hJ : ∀ j ∈ J, j.val ≤ b) :
    (J = I.filter (fun j => j.val ≤ b + 1) ↔
      J = I.filter (fun j => j.val ≤ b) ∧ Nat.succPNat b ∉ I) ∧
    (insert (Nat.succPNat b) J = I.filter (fun j => j.val ≤ b + 1) ↔
      J = I.filter (fun j => j.val ≤ b) ∧ Nat.succPNat b ∈ I) := by
  let k := Nat.succPNat b
  have hkval : k.val = b + 1 := rfl
  have hkJ : k ∉ J := by intro hk; have := hJ k hk; omega
  have hkP : k ∉ I.filter (fun j => j.val ≤ b) := by
    intro hk
    have := (Finset.mem_filter.mp hk).2
    omega
  have hfilter : I.filter (fun j => j.val ≤ b + 1) =
      if k ∈ I then insert k (I.filter (fun j => j.val ≤ b)) else I.filter (fun j => j.val ≤ b) := by
    ext j
    by_cases hk : k ∈ I
    · rw [ite_eq_left hk]
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hj, hb⟩
        by_cases he : j = k
        · exact Or.inl he
        · exact Or.inr ⟨hj, by
            have hne : j.val ≠ k.val := fun hh => he (PNat.coe_injective hh)
            omega⟩
      · rintro (he | ⟨hj, hb⟩)
        · subst j
          exact ⟨hk, hkval.le⟩
        · exact ⟨hj, by omega⟩
    · rw [ite_eq_right hk]
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj, hb⟩
        refine ⟨hj, ?_⟩
        by_contra hn
        have he : j = k := PNat.coe_injective (by omega)
        exact hk (he ▸ hj)
      · rintro ⟨hj, hb⟩
        exact ⟨hj, by omega⟩
  change (J = I.filter (fun j => j.val ≤ b + 1) ↔ J = I.filter (fun j => j.val ≤ b) ∧ k ∉ I) ∧
    (insert k J = I.filter (fun j => j.val ≤ b + 1) ↔ J = I.filter (fun j => j.val ≤ b) ∧ k ∈ I)
  rw [hfilter]
  have hinj : insert k J = insert k (I.filter (fun j => j.val ≤ b)) ↔
      J = I.filter (fun j => j.val ≤ b) := by
    constructor
    · intro he
      have hh := congrArg (fun S : Finset ℕ+ => S.erase k) he
      simpa only [Finset.erase_insert hkJ, Finset.erase_insert hkP] using hh
    · exact congrArg (insert k)
  by_cases hk : k ∈ I
  · simp only [hk, ite_true, not_true_eq_false, and_false, and_true, iff_false]
    refine ⟨?_, hinj⟩
    intro he
    exact hkJ (he ▸ Finset.mem_insert_self k _)
  · simp only [hk, ite_false, not_false_eq_true, and_true, and_false, iff_false]
    refine ⟨True.intro, ?_⟩
    intro he
    exact hkP (he ▸ Finset.mem_insert_self k J)

theorem timeEvolution_exact_pattern (L : ℕ+) (I : Finset ℕ+) (b n : ℕ)
    (hI : ∀ j ∈ I, j.val ≤ b + n) (J : Finset ℕ+)
    (hJ : ∀ j ∈ J, j.val ≤ b) (a : ℕ) :
    R.timeEvolution L (b * L.val) (n * L.val) (fun S _ => if S = I then 1 else 0) J a =
      if J = I.filter (fun j => j.val ≤ b) then R.patternEvolution L I b n a else 0 := by
  induction n generalizing b J a with
  | zero =>
    have hf : I.filter (fun j => j.val ≤ b) = I := Finset.filter_eq_self.mpr (fun j hj => by
      simpa only [Nat.add_zero] using hI j hj)
    simp only [Nat.zero_mul, timeEvolution, patternEvolution, hf]
  | succ n ih =>
    rw [R.timeEvolution_block_succ, R.taggedEvolution_split]
    have hI' : ∀ j ∈ I, j.val ≤ (b + 1) + n := fun j hj => by have := hI j hj; omega
    have hJ' : ∀ j ∈ J, j.val ≤ b + 1 := fun j hj => (hJ j hj).trans (by omega)
    have hJi : ∀ j ∈ insert (Nat.succPNat b) J, j.val ≤ b + 1 := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact le_rfl
      · exact hJ' j hj
    have h0 : R.timeEvolution L ((b + 1) * L.val) (n * L.val)
        (fun S _ => if S = I then 1 else 0) J =
        fun x => if J = I.filter (fun j => j.val ≤ b + 1) then
          R.patternEvolution L I (b + 1) n x else 0 :=
      funext (fun x => ih (b + 1) hI' J hJ' x)
    have h1 : R.timeEvolution L ((b + 1) * L.val) (n * L.val)
        (fun S _ => if S = I then 1 else 0) (insert (Nat.succPNat b) J) =
        fun x => if insert (Nat.succPNat b) J = I.filter (fun j => j.val ≤ b + 1) then
          R.patternEvolution L I (b + 1) n x else 0 :=
      funext (fun x => ih (b + 1) hI' _ hJi x)
    rw [h0, h1]
    obtain ⟨he0, he1⟩ := pattern_prefix_indicators I J b hJ
    simp only [he0, he1]
    by_cases hP : J = I.filter (fun j => j.val ≤ b) <;>
      by_cases hk : Nat.succPNat b ∈ I <;>
      simp only [hP, hk, true_and, false_and, not_true_eq_false, not_false_eq_true,
        ite_true, ite_false, patternEvolution, R.noHit_zero_function,
        R.hit_zero_function, zero_add, add_zero]

end RenewalGapLaw
end
end LeanPractice.PathOverlap.Providers
