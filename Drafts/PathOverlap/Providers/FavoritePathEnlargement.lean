module

public import LeanPractice.PathOverlap.Frozen.Revised.PathIntervalOverlap

import LeanPractice.PathOverlap.Internal.PathConcatenation
import Mathlib.Tactic

/-!
# A bounded enlargement of a family of candidate paths

The deterministic step of Section 5, following the idea of Bates, Section 3,
Claim 3.2 and (3.7). Here we round a last meeting down to a fixed grid and
join to the next candidate at the earliest feasible time. Each join preserves
all the next block's matches. Only the block being left incurs a loss.

The path exchange and floor estimates adapt the earlier full-path overlap calculations
for tails and intervals.
-/

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal
namespace FavoriteSplice

/-- Exchange tails at a meeting, preserving every earlier and later position. -/
theorem exchange_at_meeting {d N : ℕ} (hd : 0 < d)
    (s t : WalkSteps d N) (m : ℕ) (hm : m ≤ N)
    (meet : walkPositionAt hd s m hm = walkPositionAt hd t m hm) :
    ∃ u : WalkSteps d N,
      (∀ k (hk : k ≤ m), walkPositionAt hd u k (hk.trans hm) =
        walkPositionAt hd s k (hk.trans hm)) ∧
      (∀ k, m ≤ k → ∀ hk : k ≤ N, walkPositionAt hd u k hk =
        walkPositionAt hd t k hk) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  let p := fun j : Fin m => s (Fin.castAdd l j)
  let q := fun j : Fin m => t (Fin.castAdd l j)
  let v := fun j : Fin l => t (Fin.natAdd m j)
  have hp (k) (hk : k ≤ m) :
      walkPositionAt hd p k hk = walkPositionAt hd s k (hk.trans hm) := by
    simpa only [p, Fin.append_castAdd_natAdd] using
      (walkPositionAt_append_left hd p (fun j : Fin l => s (Fin.natAdd m j)) k hk).symm
  have hq : walkPositionAt hd q m le_rfl = walkPositionAt hd t m hm := by
    simpa only [q, v, Fin.append_castAdd_natAdd] using
      (walkPositionAt_append_left hd q v m le_rfl).symm
  refine ⟨Fin.append p v, fun k hk => (walkPositionAt_append_left hd p v k hk).trans (hp k hk), ?_⟩
  intro k hmk hk
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hmk
  have ha : a ≤ l := Nat.le_of_add_le_add_left hk
  rw [walkPositionAt_append_right hd p v a ha, hp m le_rfl, meet, ← hq,
    ← walkPositionAt_append_right hd q v a ha]
  simp only [q, v, Fin.append_castAdd_natAdd]

/-- Feasibility of a connection is witnessed by a third path that meets the
two candidates at ordered times. No choice of a target-dependent favorite is made. -/
theorem two_meetings {d N : ℕ} (hd : 0 < d) (s w t : WalkSteps d N)
    (m k : ℕ) (hmk : m ≤ k) (hk : k ≤ N)
    (hm : walkPositionAt hd s m (hmk.trans hk) = walkPositionAt hd w m (hmk.trans hk))
    (ht : walkPositionAt hd w k hk = walkPositionAt hd t k hk) :
    ∃ u : WalkSteps d N,
      (∀ i (hi : i ≤ m), walkPositionAt hd u i (hi.trans (hmk.trans hk)) =
        walkPositionAt hd s i (hi.trans (hmk.trans hk))) ∧
      (∀ i, k ≤ i → ∀ hi : i ≤ N, walkPositionAt hd u i hi = walkPositionAt hd t i hi) := by
  obtain ⟨v, hv, hv'⟩ := exchange_at_meeting hd s w m (hmk.trans hk) hm
  obtain ⟨u, hu, hu'⟩ := exchange_at_meeting hd v t k hk ((hv' k hmk hk).trans ht)
  exact ⟨u, fun i hi => (hu i (hi.trans hmk)).trans (hv i hi), hu'⟩

/-- Arithmetic of the two integer endpoints. The left endpoint is excluded. -/
theorem floor_span (L N j : ℕ) (hL : 0 < L) (hN : 2 * L ≤ N)
    (hj : 1 ≤ j) (ht : j ≤ L) :
    (j - 1) * N / L + 1 ≤ j * N / L ∧ j * N / L ≤ N ∧
    N ≤ 2 * L * (j * N / L - (j - 1) * N / L) := by
  let a := (j - 1) * N / L
  let b := j * N / L
  have ha : a * L ≤ (j - 1) * N := Nat.div_mul_le_self _ _
  have hb : j * N < L * (b + 1) := Nat.lt_mul_div_succ _ hL
  have hjN : (j - 1) * N + N = j * N := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
  have hab : a + 1 ≤ b := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    linarith only [ha, hjN, hN]
  have hbN : b ≤ N := calc
    b ≤ L * N / L := Nat.div_le_div_right (Nat.mul_le_mul_right N ht)
    _ = N := by rw [Nat.mul_comm L, Nat.mul_div_cancel N hL]
  refine ⟨hab, hbN, ?_⟩
  change N ≤ 2 * L * (b - a)
  have hp := Nat.sub_add_cancel (Nat.le_of_succ_le hab)
  have hprod := congrArg (fun z => z * L) hp
  linarith only [ha, hb, hjN, hprod, hN]

variable {d N : ℕ}

/-- Clipping only makes the position a function of natural times for filtering.
Every time used in a block lies in the actual horizon. -/
def pos (hd : 0 < d) (s : WalkSteps d N) (i : ℕ) : LatticeSite d :=
  walkPositionAt hd s (min i N) (min_le_right _ _)

theorem pos_eq (hd : 0 < d) (s : WalkSteps d N) (i : ℕ) (hi : i ≤ N) :
    pos hd s i = walkPositionAt hd s i hi := by
  have aux (k : ℕ) (hk : k ≤ N) (e : k = i) :
      walkPositionAt hd s k hk = walkPositionAt hd s i hi := by
    subst k
    rfl
  exact aux _ _ (min_eq_left hi)

abbrev block (L N j : ℕ) : Finset ℕ :=
  Finset.Icc ((j - 1) * N / L + 1) (j * N / L)

noncomputable def meetings (hd : 0 < d) (s t : WalkSteps d N) (L j : ℕ) : Finset ℕ :=
  (block L N j).filter (fun i => pos hd s i = pos hd t i)

theorem overlap_iff (hd : 0 < d) (s t : WalkSteps d N) (L j : ℕ)
    (ha : 1 ≤ (j - 1) * N / L + 1) (hac : (j - 1) * N / L + 1 ≤ j * N / L)
    (hc : j * N / L ≤ N) (q : ℝ) :
    q ≤ pathIntervalOverlap hd s t _ _ ha hac hc ↔
      q * (block L N j).card ≤ ((meetings hd s t L j).card : ℝ) := by
  have hp : (0 : ℝ) < (block L N j).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_Icc.mpr hac))
  unfold pathIntervalOverlap
  rw [le_div_iff₀ hp]
  let f := fun i => if pos hd s i = pos hd t i then (1 : ℝ) else 0
  have count : (∑ i ∈ block L N j, f i) = ((meetings hd s t L j).card : ℝ) :=
    Finset.sum_boole (fun i => pos hd s i = pos hd t i) _
  rw [← count, ← Finset.sum_attach (block L N j) f, ← Finset.univ_eq_attach]
  apply iff_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi := (Finset.mem_Icc.mp i.property).2.trans hc
  simp only [f, pos_eq hd _ _ hi]

/-- Choose one join at a given cut before considering a target path. A target
with two ordered meetings witnesses the feasibility of starting the suffix at
the second meeting. The chosen starting time is at least as early. -/
theorem join (hd : 0 < d) (t v : WalkSteps d N) (c : ℕ) :
    ∃ u : WalkSteps d N,
      (∀ i, i ≤ c → pos hd u i = pos hd t i) ∧
      ∀ (s : WalkSteps d N) (a k : ℕ), c ≤ a → a ≤ k → k ≤ N →
        pos hd s a = pos hd t a → pos hd s k = pos hd v k → pos hd s k = pos hd u k := by
  let feasible := fun k : ℕ => ∃ u : WalkSteps d N,
    (∀ i, i ≤ c → pos hd u i = pos hd t i) ∧
    ∀ i, k ≤ i → i ≤ N → pos hd u i = pos hd v i
  have hex : ∃ k, feasible k := ⟨N + 1, t, fun _ _ => rfl, fun i h hi => by omega⟩
  obtain ⟨u, hu, hv⟩ := Nat.find_spec hex
  refine ⟨u, hu, ?_⟩
  intro s a k hca hak hk ha hs
  have hfeas : feasible k := by
    rw [pos_eq hd _ a (hak.trans hk), pos_eq hd _ a (hak.trans hk)] at ha
    obtain ⟨w, hw, hw'⟩ := two_meetings hd t s v a k hak hk ha.symm
      (by simpa only [pos_eq hd _ k hk] using hs)
    refine ⟨w, ?_, ?_⟩
    · intro i hi
      have hiN := hi.trans (hca.trans (hak.trans hk))
      simpa only [pos_eq hd _ i hiN] using hw i (hi.trans hca)
    · intro i hki hi
      simpa only [pos_eq hd _ i hi] using hw' i hki hi
  exact hs.trans (hv k (Nat.find_min' hex hfeas) hk).symm

/-- The grid has K cuts. Its spacing costs at most half the required matches
on each block, independently of dimension, horizon and the block index. -/
theorem spacing (L K j : ℕ) (b : ℝ) (hL : 1 ≤ L) (hb : 0 < b)
    (hK : 8 * (L : ℝ) ≤ K * b) (hKN : K ≤ N) (hN : 2 * L ≤ N)
    (hj : 1 ≤ j) (hjL : j ≤ L) :
    2 * ((N / K + 1 : ℕ) : ℝ) ≤ b * (block L N j).card := by
  have hspan : N ≤ 2 * L * (block L N j).card := by
    rw [block, Nat.card_Icc, Nat.add_sub_add_right]
    exact (floor_span L N j hL hN hj hjL).2.2
  have hstep : K * (N / K + 1) ≤ 2 * N := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm K]
    have := Nat.div_mul_le_self N K
    omega
  let w := N / K + 1
  let z := (block L N j).card
  have hstep' : (K : ℝ) * w ≤ 2 * (N : ℝ) := by exact_mod_cast hstep
  have hspan' : (N : ℝ) ≤ 2 * L * (z : ℝ) := by exact_mod_cast hspan
  apply le_of_mul_le_mul_left _ (show 0 < 4 * (L : ℝ) from by positivity)
  calc
    4 * (L : ℝ) * (2 * w) = 8 * L * (w : ℝ) := by ring
    _ ≤ (K * b) * w := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)
    _ = b * (K * (w : ℝ)) := by ring
    _ ≤ b * (2 * N) := mul_le_mul_of_nonneg_left hstep' hb.le
    _ ≤ b * (2 * (2 * L * (z : ℝ))) :=
      mul_le_mul_of_nonneg_left (by gcongr) hb.le
    _ = 4 * L * (b * (z : ℝ)) := by ring

/-- Round the last meeting in the current block down to a grid cut. Every
meeting lost after the cut lies in a single interval shorter than the spacing. -/
theorem choose_cut (A : Finset ℕ) (l K w : ℕ) (hw : 0 < w)
    (hA : ∀ i ∈ A, l ≤ i ∧ i < K * w) (hsize : 2 * w ≤ A.card) :
    ∃ a ∈ A, ∃ r < K, l ≤ r * w ∧ r * w ≤ a ∧
      ∀ B : Finset ℕ, (∀ i ∈ A, i ≤ r * w → i ∈ B) → A.card ≤ B.card + w := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let a := A.max' hne
  have ha : a ∈ A := A.max'_mem hne
  let r := a / w
  have hr : r < K := (Nat.div_lt_iff_lt_mul hw).mpr (hA a ha).2
  have hcut : r * w ≤ a := Nat.div_mul_le_self _ _
  have hdist : a < r * w + w := by
    rw [← Nat.succ_mul, Nat.mul_comm]
    exact Nat.lt_mul_div_succ a hw
  let tail := Finset.Icc (r * w + 1) a
  have ht : tail.card ≤ w := by
    unfold tail
    rw [Nat.card_Icc]
    omega
  have hrest (i : ℕ) (hi : i ∈ A) (h : ¬i ≤ r * w) : i ∈ tail :=
    Finset.mem_Icc.mpr ⟨by omega, A.le_max' i hi⟩
  have hl : l ≤ r * w := by
    by_contra! h
    have sub : A ⊆ tail := fun i hi => hrest i hi (not_le.mpr (h.trans_le (hA i hi).1))
    have := (Finset.card_le_card sub).trans ht
    omega
  refine ⟨a, ha, r, hr, hl, hcut, ?_⟩
  intro B hB
  have sub : A ⊆ B ∪ tail := by
    intro i hi
    by_cases h : i ≤ r * w
    · exact Finset.mem_union_left _ (hB i hi h)
    · exact Finset.mem_union_right _ (hrest i hi h)
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ht _))

/-- Work with unnormalized counts until the last step. -/
abbrev covers (hd : 0 < d) (L : ℕ) (s t : WalkSteps d N) (j : ℕ) (b : ℝ) : Prop :=
  b * (block L N j).card ≤ ((meetings hd s t L j).card : ℝ)

/-- A single enlargement step. The new family is selected before s. For the
current block we retain at least half the required overlap, and for the next
block we retain every meeting with the second candidate. -/
theorem extend (hd : 0 < d) (L K j J : ℕ) (b : ℝ)
    (hL : 1 ≤ L) (hb : 0 < b) (hK : 8 * (L : ℝ) ≤ K * b)
    (hpos : 0 < K) (hKN : K ≤ N) (hN : 2 * L ≤ N)
    (hj : 1 ≤ j) (hjL : j + 1 ≤ L) (D : Finset (WalkSteps d N)) (hD : D.card ≤ J) :
    ∃ E : Finset (WalkSteps d N), D ⊆ E ∧ E.card ≤ J + J * J * K ∧
      ∀ s : WalkSteps d N, ∀ t ∈ D, ∀ v ∈ D,
        (∀ i, 1 ≤ i → i < j → covers hd L s t i (b / 2)) →
        covers hd L s t j b → covers hd L s v (j + 1) b →
        ∃ u ∈ E, (∀ i, 1 ≤ i → i < j + 1 → covers hd L s u i (b / 2)) ∧
          covers hd L s u (j + 1) b := by
  choose f hf hf' using fun (t v : WalkSteps d N) c => join hd t v c
  let w := N / K + 1
  let triples := (D ×ˢ D) ×ˢ Finset.range K
  let paths := triples.image (fun p => f p.1.1 p.1.2 (p.2 * w))
  have hpaths : paths.card ≤ J * J * K := by
    apply Finset.card_image_le.trans
    rw [show triples = (D ×ˢ D) ×ˢ Finset.range K from rfl, Finset.card_product,
      Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hD hD)
  refine ⟨D ∪ paths, Finset.subset_union_left, (Finset.card_union_le _ _).trans
    (Nat.add_le_add hD hpaths), ?_⟩
  intro s t ht v hv hprev hcur hnext
  have hj' : j ≤ L := (Nat.le_succ j).trans hjL
  have hs : 2 * (w : ℝ) ≤ b * (block L N j).card :=
    spacing L K j b hL hb hK hKN hN hj hj'
  have hsize : 2 * w ≤ (meetings hd s t L j).card := by
    exact_mod_cast (hs.trans hcur)
  have bound := (floor_span L N j hL hN hj hj').2.1
  have hA (i) (hi : i ∈ meetings hd s t L j) :
      (j - 1) * N / L + 1 ≤ i ∧ i < K * w := by
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
    exact ⟨hl, (hr.trans bound).trans_lt (Nat.lt_mul_div_succ N hpos)⟩
  obtain ⟨a, ha, r, hr, hlo, hcut, hkeep⟩ := choose_cut _ _ K w (Nat.succ_pos _) hA hsize
  let u := f t v (r * w)
  have hu : u ∈ paths := Finset.mem_image.mpr ⟨((t,v),r),
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ht,hv⟩, Finset.mem_range.mpr hr⟩, rfl⟩
  have hprefix (i k : ℕ) (hi : i ∈ meetings hd s t L k) (hic : i ≤ r * w) :
      i ∈ meetings hd s u L k := by
    obtain ⟨hblock, he⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hblock, he.trans (hf t v _ i hic).symm⟩
  refine ⟨u, Finset.mem_union_right _ hu, ?_, ?_⟩
  · intro k hk hkj
    rcases (Nat.le_of_lt_succ hkj).eq_or_lt with e | hlt
    · subst k
      have hcount := hkeep (meetings hd s u L j) (fun i => hprefix i j)
      have hreal : ((meetings hd s t L j).card : ℝ) ≤ (meetings hd s u L j).card + (w : ℝ) := by
        exact_mod_cast hcount
      unfold covers at hcur ⊢
      linarith only [hs, hcur, hreal]
    · have hsub : meetings hd s t L k ⊆ meetings hd s u L k := by
        intro i hi
        have hik := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
        have hbd : k * N / L ≤ (j - 1) * N / L :=
          Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
        exact hprefix i k hi ((hik.trans hbd).trans (by omega))
      exact (hprev k hk hlt).trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  · have hsub : meetings hd s v L (j + 1) ⊆ meetings hd s u L (j + 1) := by
      intro k hk
      obtain ⟨hblock, he⟩ := Finset.mem_filter.mp hk
      obtain ⟨hl, hr'⟩ := Finset.mem_Icc.mp hblock
      have hkN := hr'.trans (floor_span L N (j + 1) hL hN (Nat.succ_pos _) hjL).2.1
      obtain ⟨hab, hae⟩ := Finset.mem_filter.mp ha
      have ha' := (Finset.mem_Icc.mp hab).2
      have hak : a ≤ k := ha'.trans ((Nat.le_succ _).trans (by simpa using hl))
      exact Finset.mem_filter.mpr ⟨hblock, hf' t v _ s a k hcut hak hkN hae he⟩
    exact hnext.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))

/-- Induct on the last block treated. The size bound precedes d and N.
Past blocks have threshold b/2 and the last has threshold b. -/
theorem iterate (L K J₀ : ℕ) (b : ℝ)
    (hL : 1 ≤ L) (hb : 0 < b) (hK : 8 * (L : ℝ) ≤ K * b) (hpos : 0 < K)
    (j : ℕ) (hj : 1 ≤ j) (hjL : j ≤ L) :
    ∃ J : ℕ, ∀ (d : ℕ) (hd : 0 < d) (N : ℕ), K ≤ N → 2 * L ≤ N →
      ∀ D₁ : Finset (WalkSteps d N), D₁.card ≤ J₀ →
        ∃ D : Finset (WalkSteps d N), D₁ ⊆ D ∧ D.card ≤ J ∧
          ∀ s : WalkSteps d N,
            (∀ i, 1 ≤ i → i ≤ L → ∃ t ∈ D₁, covers hd L s t i b) →
            ∃ t ∈ D, (∀ i, 1 ≤ i → i < j → covers hd L s t i (b / 2)) ∧
              covers hd L s t j b := by
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨J₀, ?_⟩
    intro d hd N _ _ D₁ hD₁
    refine ⟨D₁, Finset.Subset.refl _, hD₁, ?_⟩
    intro s hs
    obtain ⟨t, ht, ht'⟩ := hs 1 le_rfl hL
    exact ⟨t, ht, fun _ hi he => False.elim (not_lt.mpr hi he), ht'⟩
  | succ j hj ih =>
    obtain ⟨J, hJ⟩ := ih ((Nat.le_succ j).trans hjL)
    refine ⟨J + J * J * K, ?_⟩
    intro d hd N hKN hN D₁ hD₁
    obtain ⟨D, hsub, hD, hprev⟩ := hJ d hd N hKN hN D₁ hD₁
    obtain ⟨E, hsub', hE, hstep⟩ := extend hd L K j J b hL hb hK hpos hKN hN hj hjL D hD
    refine ⟨E, hsub.trans hsub', hE, ?_⟩
    intro s hs
    obtain ⟨t, ht, hearly, hcur⟩ := hprev s hs
    obtain ⟨v, hv, hnext⟩ := hs (j + 1) (Nat.succ_pos _) hjL
    exact hstep s t ht v (hsub hv) hearly hcur hnext

end FavoriteSplice

open FavoriteSplice
public section

/-- A uniformly bounded enlargement of any initial family gives one favorite
for all blocks whenever each block has an initial favorite. -/
theorem exists_favorite_path_enlargement : (
∀ (L J₀ : ℕ) (_hL : 1 ≤ L) (b : ℝ) (_hb : 0 < b) (_hb1 : b ≤ 1),
  ∃ J N₀ : ℕ, ∃ b' : ℝ, 2 * L ≤ N₀ ∧ 0 < b' ∧
    ∀ (d : ℕ) (hd : 0 < d) (N : ℕ) (_hN : N₀ ≤ N),
      let hit := fun (s t : WalkSteps d N) (j : ℕ) (q : ℝ) =>
        let a := (j - 1) * N / L + 1
        let c := j * N / L
        ∃ (ha : 1 ≤ a) (hac : a ≤ c) (hc : c ≤ N),
          q ≤ pathIntervalOverlap hd s t a c ha hac hc
      ∀ (D₁ : Finset (WalkSteps d N)) (_hD₁ : D₁.card ≤ J₀),
        ∃ D : Finset (WalkSteps d N), D₁ ⊆ D ∧ D.card ≤ J ∧
          ∀ s : WalkSteps d N,
            (∀ j : ℕ, 1 ≤ j → j ≤ L → ∃ t ∈ D₁, hit s t j b) →
            ∃ t ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ L → hit s t j b'
) :=
by
  intro L J₀ hL b hb _hb1
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * (L : ℝ) / b)
  have hpos : 0 < K := Nat.cast_pos.mp ((by positivity : (0 : ℝ) < 8 * L / b).trans hK)
  obtain ⟨J, hJ⟩ := iterate L K J₀ b hL hb ((div_lt_iff₀ hb).mp hK).le hpos L hL le_rfl
  refine ⟨J, max (2 * L) K, b / 2, le_max_left _ _, half_pos hb, ?_⟩
  intro d hd N hN hit D₁ hD₁
  obtain ⟨hN', hKN⟩ := max_le_iff.mp hN
  obtain ⟨D, hsub, hD, hcon⟩ := hJ d hd N hKN hN' D₁ hD₁
  refine ⟨D, hsub, hD, ?_⟩
  intro s hs
  have hinit (j : ℕ) (hj : 1 ≤ j) (hjL : j ≤ L) : ∃ t ∈ D₁, covers hd L s t j b := by
    obtain ⟨t, ht, ha, hac, hc, hm⟩ := hs j hj hjL
    exact ⟨t, ht, (overlap_iff hd s t L j ha hac hc b).mp hm⟩
  obtain ⟨t, ht, hearly, hlast⟩ := hcon s hinit
  refine ⟨t, ht, ?_⟩
  intro j hj hjL
  obtain ⟨hac, hc, _⟩ := floor_span L N j hL hN' hj hjL
  have ha : 1 ≤ (j - 1) * N / L + 1 := Nat.succ_pos _
  refine ⟨ha, hac, hc, (overlap_iff hd s t L j ha hac hc _).mpr ?_⟩
  rcases hjL.eq_or_lt with e | hlt
  · subst j
    exact (mul_le_mul_of_nonneg_right (half_le_self hb.le) (Nat.cast_nonneg _)).trans hlast
  · exact hearly j hj hlt

end
end LeanPractice.PathOverlap.Internal
