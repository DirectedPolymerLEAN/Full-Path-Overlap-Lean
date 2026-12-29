module

public import LeanPractice.PathOverlap.Internal.FiniteRevealDrift
public import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic

/-! A partial profile uses the final value at revealed sites and the initial value elsewhere. -/

namespace LeanPractice.PathOverlap.Internal
public section
variable {G : Type*} [DecidableEq G]

@[expose] noncomputable def kernelReveal (a w : FiniteKernel G) (s : Finset G) : FiniteKernel G :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.filter (fun x => x ∈ s) w.coeff + Finsupp.filter (fun x => x ∉ s) a.coeff)

theorem kernelReveal_coeff (a w : FiniteKernel G) (s : Finset G) (x : G) :
    (kernelReveal a w s).coeff x = if x ∈ s then w.coeff x else a.coeff x := by
  by_cases hx : x ∈ s <;>
    simp only [kernelReveal, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.add_apply,
      Finsupp.filter_apply, hx, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false, zero_add, add_zero]

theorem kernelReveal_empty (a w : FiniteKernel G) : kernelReveal a w ∅ = a := by
  ext x
  simp only [kernelReveal_coeff, Finset.notMem_empty, ite_false]

theorem kernelReveal_full (a w : FiniteKernel G) (s : Finset G)
    (ha : a.coeff.support ⊆ s) (hw : w.coeff.support ⊆ s) : kernelReveal a w s = w := by
  ext x
  rw [kernelReveal_coeff]
  by_cases hx : x ∈ s
  · exact ite_eq_left hx
  · rw [ite_eq_right hx]
    have ha0 : a.coeff x = 0 := Finsupp.notMem_support_iff.mp (fun h => hx (ha h))
    have hw0 : w.coeff x = 0 := Finsupp.notMem_support_iff.mp (fun h => hx (hw h))
    rw [ha0, hw0]

theorem kernelReveal_nonneg (a w : FiniteKernel G) (s : Finset G)
    (ha : ∀ x, 0 ≤ a.coeff x) (hw : ∀ x, 0 ≤ w.coeff x) :
    ∀ x, 0 ≤ (kernelReveal a w s).coeff x := by
  intro x
  rw [kernelReveal_coeff]
  split_ifs
  · exact hw x
  · exact ha x

theorem kernelReveal_le_add (a w : FiniteKernel G) (s : Finset G)
    (ha : ∀ x, 0 ≤ a.coeff x) (hw : ∀ x, 0 ≤ w.coeff x) (x : G) :
    (kernelReveal a w s).coeff x ≤ (a + w).coeff x := by
  simp only [kernelReveal_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  split_ifs
  · exact le_add_of_nonneg_left (ha x)
  · exact le_add_of_nonneg_right (hw x)

theorem kernelReveal_le (a w : FiniteKernel G) (s : Finset G) (M : ℝ)
    (ha : ∀ x, a.coeff x ≤ M) (hw : ∀ x, w.coeff x ≤ M) (x : G) :
    (kernelReveal a w s).coeff x ≤ M := by
  rw [kernelReveal_coeff]
  split_ifs
  · exact hw x
  · exact ha x

theorem kernelReveal_support (a w : FiniteKernel G) (s t : Finset G)
    (ha : a.coeff.support ⊆ t) (hw : w.coeff.support ⊆ t) :
    (kernelReveal a w s).coeff.support ⊆ t := by
  intro x hx
  have hxne := Finsupp.mem_support_iff.mp hx
  rw [kernelReveal_coeff] at hxne
  by_cases hxs : x ∈ s
  · exact hw (Finsupp.mem_support_iff.mpr (by simpa only [ite_eq_left hxs] using hxne))
  · exact ha (Finsupp.mem_support_iff.mpr (by simpa only [ite_eq_right hxs] using hxne))

theorem kernelReveal_insert (a w : FiniteKernel G) (s : Finset G) (x : G) (hx : x ∉ s) :
    kernelReveal a w (insert x s) =
      kernelReveal a w s + AddMonoidAlgebra.single x (w.coeff x - a.coeff x) := by
  ext y
  simp only [kernelReveal_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hy : y = x
  · subst y
    simp only [Finset.mem_insert_self, ite_true, ite_eq_right hx]
    ring
  · simp only [Finset.mem_insert, hy, false_or, ite_eq_right (Ne.symm hy), add_zero]

theorem kernelReveal_insert_weighted (a w : FiniteKernel G) (s : Finset G) (x : G)
    (hx : x ∉ s) (Y : ℝ) (hY : w.coeff x = a.coeff x * Y) :
    kernelReveal a w (insert x s) =
      kernelReveal a w s + AddMonoidAlgebra.single x (a.coeff x * (Y - 1)) := by
  rw [kernelReveal_insert a w s x hx]
  have h : w.coeff x - a.coeff x = a.coeff x * (Y - 1) := by rw [hY]; ring
  rw [h]

variable [AddCommGroup G]

omit [DecidableEq G] in
theorem kernelMass_mono (a w : FiniteKernel G) (h : ∀ x, a.coeff x ≤ w.coeff x) :
    kernelMass a ≤ kernelMass w := by
  have hnonneg : ∀ x, 0 ≤ (w - a).coeff x := fun x => sub_nonneg.mpr (h x)
  have hm := kernelMass_nonneg (w - a) hnonneg
  rw [map_sub] at hm
  exact sub_nonneg.mp hm

theorem kernelMass_reveal_nonneg (a w : FiniteKernel G) (s : Finset G)
    (ha : ∀ x, 0 ≤ a.coeff x) (hw : ∀ x, 0 ≤ w.coeff x) :
    0 ≤ kernelMass (kernelReveal a w s) :=
  kernelMass_nonneg _ (kernelReveal_nonneg a w s ha hw)

theorem kernelMass_reveal_le (a w : FiniteKernel G) (s : Finset G)
    (ha : ∀ x, 0 ≤ a.coeff x) (hw : ∀ x, 0 ≤ w.coeff x) :
    kernelMass (kernelReveal a w s) ≤ kernelMass a + kernelMass w := by
  simpa only [map_add] using kernelMass_mono (kernelReveal a w s) (a + w)
    (kernelReveal_le_add a w s ha hw)

theorem kernelMass_reveal_insert (a w : FiniteKernel G) (s : Finset G) (x : G) (hx : x ∉ s) :
    kernelMass (kernelReveal a w (insert x s)) =
      kernelMass (kernelReveal a w s) + w.coeff x - a.coeff x := by
  rw [kernelReveal_insert a w s x hx, map_add, kernelMass_single]
  ring

theorem kernelPotential_reveal_insert (K a w : FiniteKernel G) (hK : kernelReflect K = K)
    (s : Finset G) (x : G) (hx : x ∉ s) :
    kernelPotential K (kernelReveal a w (insert x s)) =
      kernelPotential K (kernelReveal a w s) +
        2 * (w.coeff x - a.coeff x) * (K * kernelReveal a w s).coeff x +
        K.coeff 0 * (w.coeff x - a.coeff x) ^ 2 := by
  rw [kernelReveal_insert a w s x hx, kernelPotential_site_update K _ hK]

end
end LeanPractice.PathOverlap.Internal
