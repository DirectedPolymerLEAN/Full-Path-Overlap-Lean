module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.ConditionalRenewalExpectation
import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingShift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

/-! Explicit finite-carrier conversions for the old conditional renewal law.
The ambient manuscript times are physical; no time is shifted implicitly. -/

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

theorem sum_source_patterns_eq_absolute {N : ℕ} (a b : Fin (N + 1)) (_hab : a ≤ b)
    (F : Finset ℕ → ℝ) :
    (∑ A : {A : Finset ↥(Finset.Icc (1 : ℕ) N) //
      (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
        max a.val (A.sup (fun k => k.val)) = b.val},
      F (A.val.map (Function.Embedding.subtype _))) =
    ∑ B : {B : ↥(Finset.Icc (a.val + 1) b.val).powerset //
      max a.val (B.val.sup id) = b.val}, F B.val.val := by
  let toAbs : {A : Finset ↥(Finset.Icc (1 : ℕ) N) //
      (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
        max a.val (A.sup (fun k => k.val)) = b.val} →
      {B : ↥(Finset.Icc (a.val + 1) b.val).powerset //
        max a.val (B.val.sup id) = b.val} := fun A =>
    ⟨⟨A.val.map (Function.Embedding.subtype _), by
      apply Finset.mem_powerset.mpr
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
      have h := A.property.1 j hj
      change j.val ∈ Finset.Icc (a.val + 1) b.val
      exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩⟩, by
      change max a.val ((A.val.map (Function.Embedding.subtype _)).sup id) = b.val
      rw [Finset.sup_map]
      exact A.property.2⟩
  apply Finset.sum_bij (fun A _ => toAbs A)
  · intro A _
    exact Finset.mem_univ _
  · intro A _ A' _ h
    apply Subtype.ext
    apply Finset.map_injective (Function.Embedding.subtype _)
    exact congrArg (fun B => B.val.val) h
  · intro B _
    have hB : B.val.val ⊆ Finset.Icc (a.val + 1) b.val :=
      Finset.mem_powerset.mp B.val.property
    have hall : ∀ k ∈ B.val.val, k ∈ Finset.Icc (1 : ℕ) N := by
      intro k hk
      have h := Finset.mem_Icc.mp (hB hk)
      have hb := b.isLt
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let A : Finset ↥(Finset.Icc (1 : ℕ) N) :=
      B.val.val.subtype (fun k => k ∈ Finset.Icc (1 : ℕ) N)
    have hmap : A.map (Function.Embedding.subtype _) = B.val.val :=
      Finset.subtype_map_of_mem hall
    have hA : (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
        max a.val (A.sup (fun k => k.val)) = b.val := by
      constructor
      · intro k hk
        have h := Finset.mem_Icc.mp (hB (Finset.mem_subtype.mp hk))
        exact ⟨by omega, h.2⟩
      · have hsup : A.sup (fun k => k.val) = B.val.val.sup id := by
          rw [← hmap, Finset.sup_map]
          rfl
        rw [hsup]
        exact B.property
    refine ⟨⟨A, hA⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hmap
  · intro A _
    rfl

theorem shift_back_image (a : ℕ) (B : Finset ℕ) (hB : ∀ k ∈ B, a < k) :
    (B.image (fun k => k - a)).map (addLeftEmbedding a) = B := by
  calc
    _ = B.image (fun k => a + (k - a)) := by
      rw [Finset.map_eq_image, Finset.image_image]
      rfl
    _ = B.image id := Finset.image_congr (fun k hk => Nat.add_sub_of_le (hB k hk).le)
    _ = B := Finset.image_id

theorem unshift_map (a : ℕ) (B : Finset ℕ) :
    (B.map (addLeftEmbedding a)).image (fun k => k - a) = B := by
  simp only [Finset.map_eq_image, Finset.image_image, Function.comp_def,
    addLeftEmbedding_apply, Nat.add_sub_cancel_left]
  change B.image id = B
  exact Finset.image_id


theorem sum_endpoint_patterns_eq_powerset (S : Finset ℕ) (a b : ℕ)
    (F : Finset ℕ → ℝ) :
    (∑ B : {B : ↥S.powerset // max a (B.val.sup id) = b}, F B.val.val) =
      ∑ B ∈ S.powerset, if max a (B.sup id) = b then F B else 0 := by
  calc
    _ = ∑ B ∈ S.powerset.filter (fun B => max a (B.sup id) = b), F B := by
      apply Finset.sum_bij (fun B _ => B.val.val)
      · intro B _
        exact Finset.mem_filter.mpr ⟨B.val.property, B.property⟩
      · intro B _ C _ h
        apply Subtype.ext
        exact Subtype.ext h
      · intro B hB
        obtain ⟨hmem, hterm⟩ := Finset.mem_filter.mp hB
        exact ⟨⟨⟨B, hmem⟩, hterm⟩, Finset.mem_univ _, rfl⟩
      · intro B _
        rfl
    _ = _ := Finset.sum_filter _ _

theorem map_positive_interval (a t : ℕ) :
    (Finset.Icc 1 t).map (addLeftEmbedding a) = Finset.Icc (a + 1) (a + t) := by
  ext k
  simp only [Finset.mem_map, addLeftEmbedding_apply, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro hk
    exact ⟨k - a, by omega, by omega⟩

/-- A physical pattern between a and b is translated explicitly to positive
relative times through b-a. Equal endpoints retain exactly the empty pattern. -/
theorem sum_source_patterns_eq_shifted {N : ℕ} (a b : Fin (N + 1)) (hab : a ≤ b)
    (F : Finset ℕ → ℝ) :
    (∑ A : {A : Finset ↥(Finset.Icc (1 : ℕ) N) //
      (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
        max a.val (A.sup (fun k => k.val)) = b.val},
      F (A.val.map (Function.Embedding.subtype _))) =
      ∑ B ∈ (Finset.Icc 1 (b.val - a.val)).powerset,
        if B.sup id = b.val - a.val then F (B.map (addLeftEmbedding a.val)) else 0 := by
  rw [sum_source_patterns_eq_absolute a b hab F,
    sum_endpoint_patterns_eq_powerset]
  have hab' : a.val ≤ b.val := hab
  have hset : Finset.Icc (a.val + 1) b.val =
      (Finset.Icc 1 (b.val - a.val)).map (addLeftEmbedding a.val) := by
    rw [map_positive_interval, Nat.add_sub_of_le hab']
  rw [hset, ConstrainedSummability.sum_powerset_map]
  apply Finset.sum_congr rfl
  intro B _
  have hsup : max a.val ((B.map (addLeftEmbedding a.val)).sup id) =
      a.val + B.sup id := by
    simpa only [Nat.add_zero, Nat.zero_max] using
      ConstrainedSummability.max_sup_map_add a.val 0 B
  have hterm : max a.val ((B.map (addLeftEmbedding a.val)).sup id) = b.val ↔
      B.sup id = b.val - a.val := by
    rw [hsup]
    omega
  simp only [hterm]

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
