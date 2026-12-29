module

public import LeanPractice.PathOverlap.Internal.LowTemperature.PathDensityIdentity
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! Finite-box geometry for the dimension-one argument.
Times run from one through N. The spatial coordinate lies in [-M,M].
The box and path set are local expressions, with no new polymer object.
-/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem card_one_dimensional_physical_box (N M : ℕ) :
    let A : Finset (ℕ+ × LatticeSite 1) := Finset.univ.image
      (fun q : ↥(Finset.Icc (1 : ℕ) N) × ↥(Finset.Icc (-(M : ℤ)) (M : ℤ)) =>
        ((⟨q.1.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp q.1.property).1⟩ : ℕ+), fun _ : Fin 1 => q.2.val))
    A.card = N * (2 * M + 1) := by
  let f : ↥(Finset.Icc (1 : ℕ) N) × ↥(Finset.Icc (-(M : ℤ)) (M : ℤ)) →
      ℕ+ × LatticeSite 1 := fun q =>
    ((⟨q.1.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Finset.mem_Icc.mp q.1.property).1⟩ : ℕ+), fun _ : Fin 1 => q.2.val)
  have hf : Function.Injective f := by
    intro q r h
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun p : ℕ+ × LatticeSite 1 => p.1.val) h
    · apply Subtype.ext
      exact congrArg (fun p : ℕ+ × LatticeSite 1 => p.2 0) h
  have hc : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
    rw [Int.card_Icc]
    omega
  change (Finset.univ.image f).card = _
  rw [Finset.card_image_of_injective _ hf]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
    Nat.card_Icc, Nat.add_sub_cancel, hc]

theorem mem_one_dimensional_physical_box_iff (N M : ℕ) (p : ℕ+ × LatticeSite 1) :
    let A : Finset (ℕ+ × LatticeSite 1) := Finset.univ.image
      (fun q : ↥(Finset.Icc (1 : ℕ) N) × ↥(Finset.Icc (-(M : ℤ)) (M : ℤ)) =>
        ((⟨q.1.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp q.1.property).1⟩ : ℕ+), fun _ : Fin 1 => q.2.val))
    p ∈ A ↔ p.1.val ∈ Finset.Icc (1 : ℕ) N ∧ -(M : ℤ) ≤ p.2 0 ∧ p.2 0 ≤ M := by
  constructor
  · intro hp
    obtain ⟨⟨k, z⟩, _, hp⟩ := Finset.mem_image.mp hp
    subst p
    exact ⟨k.property, Finset.mem_Icc.mp z.property⟩
  · rintro ⟨hk, hl, hu⟩
    let k : ↥(Finset.Icc (1 : ℕ) N) := ⟨p.1.val, hk⟩
    let z : ↥(Finset.Icc (-(M : ℤ)) (M : ℤ)) :=
      ⟨p.2 0, Finset.mem_Icc.mpr ⟨hl, hu⟩⟩
    apply Finset.mem_image.mpr
    refine ⟨(k, z), Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl

theorem physical_path_sites_subset_one_dimensional_box_iff {N : ℕ} (M : ℕ)
    (s : WalkSteps 1 N) :
    let A : Finset (ℕ+ × LatticeSite 1) := Finset.univ.image
      (fun q : ↥(Finset.Icc (1 : ℕ) N) × ↥(Finset.Icc (-(M : ℤ)) (M : ℤ)) =>
        ((⟨q.1.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp q.1.property).1⟩ : ℕ+), fun _ : Fin 1 => q.2.val))
    let B : Finset (ℕ+ × LatticeSite 1) := Finset.univ.image
      (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt Nat.zero_lt_one s k.val (Finset.mem_Icc.mp k.property).2))
    B ⊆ A ↔ ∀ k : ↥(Finset.Icc (1 : ℕ) N),
      |(walkPositionAt Nat.zero_lt_one s k.val (Finset.mem_Icc.mp k.property).2 0 : ℝ)|
        ≤ (M : ℝ) := by
  constructor
  · intro h k
    have hp := h (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hx := (mem_one_dimensional_physical_box_iff N M _).mp hp
    rw [abs_le]
    constructor
    · exact_mod_cast hx.2.1
    · exact_mod_cast hx.2.2
  · intro h p hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
    apply (mem_one_dimensional_physical_box_iff N M _).mpr
    refine ⟨k.property, ?_, ?_⟩
    · exact_mod_cast (abs_le.mp (h k)).1
    · exact_mod_cast (abs_le.mp (h k)).2

theorem physical_path_box_inter_eq_of_not_exit {N : ℕ} (M : ℕ)
    (s : WalkSteps 1 N)
    (h : ¬ ∃ k : ↥(Finset.Icc (1 : ℕ) N),
      (M : ℝ) <
        |(walkPositionAt Nat.zero_lt_one s k.val (Finset.mem_Icc.mp k.property).2 0 : ℝ)|) :
    let A : Finset (ℕ+ × LatticeSite 1) := Finset.univ.image
      (fun q : ↥(Finset.Icc (1 : ℕ) N) × ↥(Finset.Icc (-(M : ℤ)) (M : ℤ)) =>
        ((⟨q.1.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp q.1.property).1⟩ : ℕ+), fun _ : Fin 1 => q.2.val))
    let B : Finset (ℕ+ × LatticeSite 1) := Finset.univ.image
      (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt Nat.zero_lt_one s k.val (Finset.mem_Icc.mp k.property).2))
    A ∩ B = B := by
  apply Finset.inter_eq_right.mpr
  apply (physical_path_sites_subset_one_dimensional_box_iff M s).mpr
  intro k
  exact le_of_not_gt (fun hk => h ⟨k, hk⟩)

theorem card_physical_path_box_inter_of_not_exit {N : ℕ} (M : ℕ)
    (s : WalkSteps 1 N)
    (h : ¬ ∃ k : ↥(Finset.Icc (1 : ℕ) N),
      (M : ℝ) <
        |(walkPositionAt Nat.zero_lt_one s k.val (Finset.mem_Icc.mp k.property).2 0 : ℝ)|) :
    let A : Finset (ℕ+ × LatticeSite 1) := Finset.univ.image
      (fun q : ↥(Finset.Icc (1 : ℕ) N) × ↥(Finset.Icc (-(M : ℤ)) (M : ℤ)) =>
        ((⟨q.1.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp q.1.property).1⟩ : ℕ+), fun _ : Fin 1 => q.2.val))
    let B : Finset (ℕ+ × LatticeSite 1) := Finset.univ.image
      (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt Nat.zero_lt_one s k.val (Finset.mem_Icc.mp k.property).2))
    (A ∩ B).card = N := by
  dsimp only
  rw [physical_path_box_inter_eq_of_not_exit M s h]
  exact card_physical_path_sites Nat.zero_lt_one s

theorem physical_path_box_not_full_iff_exit {N : ℕ} (M : ℕ)
    (s : WalkSteps 1 N) :
    let A : Finset (ℕ+ × LatticeSite 1) := Finset.univ.image
      (fun q : ↥(Finset.Icc (1 : ℕ) N) × ↥(Finset.Icc (-(M : ℤ)) (M : ℤ)) =>
        ((⟨q.1.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp q.1.property).1⟩ : ℕ+), fun _ : Fin 1 => q.2.val))
    let B : Finset (ℕ+ × LatticeSite 1) := Finset.univ.image
      (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
        ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt Nat.zero_lt_one s k.val (Finset.mem_Icc.mp k.property).2))
    A ∩ B ≠ B ↔ ∃ k : ↥(Finset.Icc (1 : ℕ) N),
      (M : ℝ) <
        |(walkPositionAt Nat.zero_lt_one s k.val (Finset.mem_Icc.mp k.property).2 0 : ℝ)| := by
  dsimp only
  have hs := physical_path_sites_subset_one_dimensional_box_iff M s
  dsimp only at hs
  rw [ne_eq, Finset.inter_eq_right, hs]
  simp only [not_forall, not_le]

end
end LeanPractice.PathOverlap.Internal.LowTemperature
