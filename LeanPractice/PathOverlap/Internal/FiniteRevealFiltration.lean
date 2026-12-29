module

public import LeanPractice.PathOverlap.Internal.CoordinateSigmaAlgebras
public import LeanPractice.PathOverlap.Internal.FiniteSiteEnumeration
public import Mathlib.Data.PNat.Basic
public import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic

/-! A deterministic finite row enumeration and the information before each reveal. -/

open MeasureTheory ProbabilityTheory
namespace LeanPractice.PathOverlap.Internal
public section

@[expose] def revealRow (m : ℕ+) (r : ℕ) : ℕ+ :=
  ⟨r / m.val + 1, Nat.succ_pos _⟩

theorem revealRow_zero (m : ℕ+) : revealRow m 0 = 1 := by
  apply Subtype.ext
  change 0 / m.val + 1 = (1 : ℕ)
  rw [Nat.zero_div]

theorem revealRow_le_of_lt (m : ℕ+) (r N : ℕ) (h : r < N * m.val) :
    (revealRow m r).val ≤ N := by
  have hq := (Nat.div_lt_iff_lt_mul m.pos).mpr h
  change r / m.val + 1 ≤ N
  omega

theorem reveal_mod_succ (m : ℕ+) (r : ℕ) :
    (r + 1) % m.val = if r % m.val + 1 = m.val then 0 else r % m.val + 1 := by
  have he : (r + 1) % m.val = (r % m.val + 1) % m.val := by
    rw [Nat.add_mod r 1 m.val, Nat.add_mod (r % m.val) 1 m.val, Nat.mod_mod]
  rw [he]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have hm := Nat.mod_lt r m.pos; omega)

theorem reveal_div_succ (m : ℕ+) (r : ℕ) :
    (r + 1) / m.val = r / m.val + if r % m.val + 1 = m.val then 1 else 0 := by
  split_ifs with h
  · apply Nat.succ_div_of_mod_eq_zero
    rw [reveal_mod_succ, ite_eq_left h]
  · rw [Nat.add_zero]
    apply Nat.succ_div_of_mod_ne_zero
    rw [reveal_mod_succ, ite_eq_right h]
    omega

@[expose] noncomputable def revealObserved {G : Type*} [DecidableEq G]
    (s : Finset G) (hs : s.Nonempty) (r : ℕ) : Set (ℕ+ × G) :=
  let m : ℕ+ := ⟨s.card, Finset.card_pos.mpr hs⟩
  {j | j.1.val ≤ r / m.val ∨
    (j.1.val = (revealRow m r).val ∧ j.2 ∈ sitePrefix s (r % m.val))}

theorem mem_revealObserved {G : Type*} [DecidableEq G]
    (s : Finset G) (hs : s.Nonempty) (r : ℕ) (j : ℕ+ × G) :
    j ∈ revealObserved s hs r ↔ j.1.val ≤ r / s.card ∨
      (j.1.val = r / s.card + 1 ∧ j.2 ∈ sitePrefix s (r % s.card)) := Iff.rfl

theorem revealObserved_zero {G : Type*} [DecidableEq G]
    (s : Finset G) (hs : s.Nonempty) : revealObserved s hs 0 = ∅ := by
  ext j
  constructor
  · intro hj
    rw [mem_revealObserved] at hj
    rcases hj with hp | ⟨_, hm⟩
    · rw [Nat.zero_div] at hp
      exact ((Nat.not_le.mpr j.1.pos) hp).elim
    · rw [Nat.zero_mod, sitePrefix_zero] at hm
      exact (Finset.notMem_empty _ hm).elim
  · intro hj
    exact hj.elim

theorem revealObserved_mono {G : Type*} [DecidableEq G]
    (s : Finset G) (hs : s.Nonempty) : Monotone (revealObserved s hs) := by
  intro r t hrt j hj
  rw [mem_revealObserved] at hj ⊢
  have hq : r / s.card ≤ t / s.card := Nat.div_le_div_right hrt
  rcases hj with hp | ⟨hp, hm⟩
  · exact Or.inl (hp.trans hq)
  · by_cases he : r / s.card = t / s.card
    · refine Or.inr ⟨by omega, ?_⟩
      apply sitePrefix_mono s (show r % s.card ≤ t % s.card from ?_) hm
      have hr := Nat.mod_add_div r s.card
      have ht := Nat.mod_add_div t s.card
      rw [← he] at ht
      omega
    · left
      omega

theorem revealObserved_next_notMem {G : Type*} [DecidableEq G]
    (s : Finset G) (hs : s.Nonempty) (r : ℕ) :
    (revealRow ⟨s.card, Finset.card_pos.mpr hs⟩ r,
      cyclicSite s hs (r % s.card)) ∉ revealObserved s hs r := by
  rw [mem_revealObserved]
  rintro (hp | ⟨_, hm⟩)
  · change r / s.card + 1 ≤ r / s.card at hp
    omega
  · exact cyclicSite_notMem_prefix s hs (r % s.card)
      (Nat.mod_lt r (Finset.card_pos.mpr hs)) hm

theorem revealRow_boundary (m : ℕ+) (k : ℕ) :
    (revealRow m (k * m.val)).val = k + 1 := by
  change k * m.val / m.val + 1 = k + 1
  rw [Nat.mul_div_left k m.pos]

theorem revealRow_mono (m : ℕ+) : Monotone (fun r => (revealRow m r).val) := by
  intro r t h
  exact Nat.add_le_add_right (Nat.div_le_div_right h) 1

theorem revealObserved_boundary {G : Type*} [DecidableEq G]
    (s : Finset G) (hs : s.Nonempty) (k : ℕ) :
    revealObserved s hs (k * s.card) = {j | j.1.val ≤ k} := by
  ext j
  rw [mem_revealObserved, Nat.mul_div_left k (Finset.card_pos.mpr hs),
    Nat.mul_mod_left, sitePrefix_zero]
  simp only [Finset.notMem_empty, and_false, or_false, Set.mem_ofPred_eq]

@[expose] noncomputable def revealFiltration {G Ω : Type*} [DecidableEq G]
    [mΩ : MeasurableSpace Ω] (ω : (ℕ+ × G) → Ω → ℝ)
    (hMeas : ∀ j, Measurable (ω j)) (s : Finset G) (hs : s.Nonempty) (N : ℕ) :
    Filtration ℕ mΩ where
  seq r := coordinateSigma ω (revealObserved s hs (min r (N * s.card)))
  mono' := fun _ _ h => coordinateSigma_mono ω
    (revealObserved_mono s hs (min_le_min h le_rfl))
  le' _r := coordinateSigma_le ω hMeas _

theorem revealFiltration_zero {G Ω : Type*} [DecidableEq G] [MeasurableSpace Ω]
    (ω : (ℕ+ × G) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j))
    (s : Finset G) (hs : s.Nonempty) (N : ℕ) : revealFiltration ω hMeas s hs N 0 = ⊥ := by
  change coordinateSigma ω (revealObserved s hs (min 0 (N * s.card))) = ⊥
  rw [Nat.zero_min, revealObserved_zero, coordinateSigma_empty]

theorem reveal_next_independent {G Ω : Type*} [DecidableEq G] [MeasurableSpace Ω]
    (P : Measure Ω) (ω : (ℕ+ × G) → Ω → ℝ)
    (hMeas : ∀ j, Measurable (ω j)) (hIndep : iIndepFun ω P)
    (s : Finset G) (hs : s.Nonempty) (N r : ℕ) (hr : r < N * s.card) :
    Indep (MeasurableSpace.comap
      (ω (revealRow ⟨s.card, Finset.card_pos.mpr hs⟩ r, cyclicSite s hs (r % s.card)))
      inferInstance) (revealFiltration ω hMeas s hs N r) P := by
  change Indep _ (coordinateSigma ω (revealObserved s hs (min r (N * s.card)))) P
  rw [Nat.min_eq_left hr.le]
  exact indep_coordinate_of_notMem P ω hMeas hIndep _ (revealObserved_next_notMem s hs r)

end
end LeanPractice.PathOverlap.Internal
