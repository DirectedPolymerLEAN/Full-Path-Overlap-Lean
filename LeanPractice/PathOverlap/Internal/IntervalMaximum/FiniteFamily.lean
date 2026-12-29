module

public import LeanPractice.PathOverlap.Internal.IntervalDisorderBasics
import LeanPractice.PathOverlap.Internal.FinitePartitionMaxima
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! Finite maxima over all inclusive nonempty intervals. -/

open MeasureTheory Set
open scoped Classical

namespace LeanPractice.PathOverlap.Internal.IntervalMaximum
public section

/-- The pointwise supremum is an attained finite maximum. Integrability and
any common upper bound on the entries pass to that maximum. -/
theorem interval_maximum_spec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℕ+) (g : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ N.val → Ω → ℝ) (B : Ω → ℝ)
    (hi : ∀ a b ha hab hb, Integrable (g a b ha hab hb) P)
    (hu : ∀ a b ha hab hb z, g a b ha hab hb z ≤ B z) :
    let E := fun z => sSup {q : ℝ | ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      q = g a b ha hab hb z}
    Integrable E P ∧ ∀ z, E z ≤ B z := by
  intro E
  let A (z : Ω) := {q : ℝ | ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
    q = g a b ha hab hb z}
  have hne (z : Ω) : (A z).Nonempty := ⟨_, 1, N.val, le_rfl, N.property, le_rfl, rfl⟩
  have hf (z : Ω) : (A z).Finite := by
    apply (finite_interval_value_family N.val 0 (fun a b ha hab hb => g a b ha hab hb z)).subset
    rintro q ⟨a, b, ha, hab, hb, he⟩
    exact ⟨a, b, ha, hab, hb, by rw [zero_mul]; exact Nat.cast_nonneg _, he⟩
  constructor
  · let J := {p : Fin (N.val + 1) × Fin (N.val + 1) //
      1 ≤ p.1.val ∧ p.1.val ≤ p.2.val}
    let index (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val) : J :=
      ⟨(⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩, ⟨b, Nat.lt_succ_of_le hb⟩), ha, hab⟩
    let : Nonempty J := ⟨index 1 N.val le_rfl N.property le_rfl⟩
    let f (i : J) := g i.val.1.val i.val.2.val i.property.1 i.property.2
      (Nat.le_of_lt_succ i.val.2.isLt)
    apply integrable_of_finite_maximum P f E (fun _ => hi _ _ _ _ _)
    · intro z i
      exact le_csSup (hf z).bddAbove ⟨i.val.1.val, i.val.2.val, i.property.1, i.property.2,
        Nat.le_of_lt_succ i.val.2.isLt, rfl⟩
    · intro z
      obtain ⟨a, b, ha, hab, hb, he⟩ := (hne z).csSup_mem (hf z)
      exact ⟨index a b ha hab hb, he.symm⟩
  · intro z
    apply csSup_le (hne z)
    rintro _ ⟨a, b, ha, hab, hb, rfl⟩
    exact hu a b ha hab hb z

end
end LeanPractice.PathOverlap.Internal.IntervalMaximum
