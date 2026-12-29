module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
import Lean.Elab.Tactic.Omega

/-! Literal finite endpoint pairs: ordered pairs in interior blocks, and a
fixed right endpoint in the final block. No physical endpoint is selected. -/
open scoped Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
public section

theorem endpoint_pair_mem_iff (s R : ℕ) (terminal : Prop) [Decidable terminal]
    (v : ℕ×ℕ) :
    v∈(if terminal then (Finset.Icc (s+1) R).image (fun a=>(a,R)) else
      ((Finset.Icc (s+1) R)×ˢ(Finset.Icc (s+1) R)).filter (fun v:ℕ×ℕ=>v.1≤v.2)) ↔
    s+1≤v.1 ∧ v.1≤v.2 ∧ v.2≤R ∧ (terminal→v.2=R) := by
  by_cases ht : terminal
  · rw [ite_eq_left ht]
    constructor
    · rintro hv
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hv
      have ha':=Finset.mem_Icc.mp ha
      exact ⟨ha'.1,ha'.2,le_rfl,fun _=>rfl⟩
    · rintro ⟨hlo,hab,hhi,hR⟩
      exact Finset.mem_image.mpr ⟨v.1,Finset.mem_Icc.mpr ⟨hlo,hab.trans hhi⟩,
        Prod.ext rfl (hR ht).symm⟩
  · rw [ite_eq_right ht]
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hlo,_⟩,⟨_,hhi⟩⟩,hab⟩
      exact ⟨hlo,hab,hhi,fun h=>(ht h).elim⟩
    · rintro ⟨hlo,hab,hhi,_⟩
      exact ⟨⟨⟨hlo,hab.trans hhi⟩,⟨hlo.trans hab,hhi⟩⟩,hab⟩

theorem positive_block_start_add_length (a L : ℕ+) :
    (a.val-1)*L.val+L.val=a.val*L.val := by
  calc
    _ = (a.val-1+1)*L.val := by rw [Nat.add_mul,Nat.one_mul]
    _ = _ := by rw [Nat.sub_add_cancel a.pos]

theorem endpoint_full_span_mem (n : ℕ) (L : ℕ+) (ν : Fin (n+1)→ℕ+)
    (j : Fin (n+1)) :
    let s := fun j=>((ν j).val-1)*L.val
    let R := fun j=>(ν j).val*L.val
    let P := fun j=>if j=Fin.last n then (Finset.Icc (s j+1) (R j)).image (fun a=>(a,R j)) else
      ((Finset.Icc (s j+1) (R j))×ˢ(Finset.Icc (s j+1) (R j))).filter (fun v:ℕ×ℕ=>v.1≤v.2)
    (s j+1,R j)∈P j := by
  dsimp only
  apply (endpoint_pair_mem_iff _ _ _ _).mpr
  have he:=positive_block_start_add_length (ν j) L
  have hL:=L.pos
  exact ⟨le_rfl,by omega,le_rfl,fun _=>rfl⟩

theorem endpoint_family_bounds (n : ℕ) (L : ℕ+) (ν : Fin (n+1)→ℕ+) :
    let s := fun j=>((ν j).val-1)*L.val
    let R := fun j=>(ν j).val*L.val
    let P := fun j=>if j=Fin.last n then (Finset.Icc (s j+1) (R j)).image (fun a=>(a,R j)) else
      ((Finset.Icc (s j+1) (R j))×ˢ(Finset.Icc (s j+1) (R j))).filter (fun v:ℕ×ℕ=>v.1≤v.2)
    ∀ x:(j:Fin (n+1))→↥(P j), ∀ j,
      s j+1≤(x j).val.1 ∧ (x j).val.1≤(x j).val.2 ∧ (x j).val.2≤R j := by
  dsimp only
  intro x j
  have h:=(endpoint_pair_mem_iff _ _ _ _).mp (x j).property
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem endpoint_family_terminal_exit (n : ℕ) (L : ℕ+) (ν : Fin (n+1)→ℕ+) :
    let s := fun j=>((ν j).val-1)*L.val
    let R := fun j=>(ν j).val*L.val
    let P := fun j=>if j=Fin.last n then (Finset.Icc (s j+1) (R j)).image (fun a=>(a,R j)) else
      ((Finset.Icc (s j+1) (R j))×ˢ(Finset.Icc (s j+1) (R j))).filter (fun v:ℕ×ℕ=>v.1≤v.2)
    ∀ x:(j:Fin (n+1))→↥(P j), (x (Fin.last n)).val.2=R (Fin.last n) := by
  dsimp only
  intro x
  exact ((endpoint_pair_mem_iff _ _ _ _).mp (x (Fin.last n)).property).2.2.2 rfl

theorem endpoint_span_nonneg {a b : ℕ} (hab : a≤b) :
    0≤(b:ℝ)-(a:ℝ) ∧ ((b-a:ℕ):ℝ)=(b:ℝ)-(a:ℝ) :=
  ⟨sub_nonneg.mpr (Nat.cast_le.mpr hab),Nat.cast_sub hab⟩


theorem endpoint_family_spans_nonneg (n : ℕ) (L : ℕ+) (ν : Fin (n+1)→ℕ+) :
    let s := fun j=>((ν j).val-1)*L.val
    let R := fun j=>(ν j).val*L.val
    let P := fun j=>if j=Fin.last n then (Finset.Icc (s j+1) (R j)).image (fun a=>(a,R j)) else
      ((Finset.Icc (s j+1) (R j))×ˢ(Finset.Icc (s j+1) (R j))).filter (fun v:ℕ×ℕ=>v.1≤v.2)
    ∀ x:(j:Fin (n+1))→↥(P j), ∀j,
      0≤((x j).val.2:ℝ)-((x j).val.1:ℝ) ∧
      (((x j).val.2-(x j).val.1:ℕ):ℝ)=((x j).val.2:ℝ)-((x j).val.1:ℝ) := by
  dsimp only
  intro x j
  exact endpoint_span_nonneg (endpoint_family_bounds n L ν x j).2.1

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
