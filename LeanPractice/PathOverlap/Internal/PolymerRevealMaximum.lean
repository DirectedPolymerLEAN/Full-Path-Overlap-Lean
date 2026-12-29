module

public import LeanPractice.PathOverlap.Internal.PolymerRevealMartingale
import Mathlib.Tactic

/-! The actual finite reveal maximum and its full maximum characterization. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace LeanPractice.PathOverlap.Internal
public section
variable {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)

@[expose] noncomputable def polymerRevealMaximum
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N * (latticeBox d (N + 1)).card + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (polymerRevealTotal hd ν β hExp ω N)

theorem polymerRevealMaximum_spec
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    (∀ r ≤ N * (latticeBox d (N + 1)).card,
      polymerRevealTotal hd ν β hExp ω N r ≤ polymerRevealMaximum hd ν β hExp ω N) ∧
    (∃ r ≤ N * (latticeBox d (N + 1)).card,
      polymerRevealTotal hd ν β hExp ω N r = polymerRevealMaximum hd ν β hExp ω N) ∧
    (∀ a : ℝ, (∀ r ≤ N * (latticeBox d (N + 1)).card,
      polymerRevealTotal hd ν β hExp ω N r ≤ a) → polymerRevealMaximum hd ν β hExp ω N ≤ a) := by
  let R := N * (latticeBox d (N + 1)).card
  have hne : (Finset.range (R + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos R)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    exact Finset.le_sup' (polymerRevealTotal hd ν β hExp ω N)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  · obtain ⟨r, hr, he⟩ := Finset.exists_mem_eq_sup' hne (polymerRevealTotal hd ν β hExp ω N)
    exact ⟨r, Nat.le_of_lt_succ (Finset.mem_range.mp hr), he.symm⟩
  · intro a ha
    exact Finset.sup'_le hne _ (fun r hr => ha r (Nat.le_of_lt_succ (Finset.mem_range.mp hr)))

theorem one_le_polymerRevealMaximum (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    1 ≤ polymerRevealMaximum hd ν β hExp ω N := by
  have h := (polymerRevealMaximum_spec hd ν β hExp ω N).1 0 (Nat.zero_le _)
  rwa [polymerRevealTotal_zero] at h

theorem planeMax_le_polymerRevealMaximum (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    normalizedPartitionFunctionMax hd ν β hExp ω N ≤ polymerRevealMaximum hd ν β hExp ω N := by
  obtain ⟨k, hk, he⟩ := (normalizedPartitionFunctionMaxima_spec d hd ν β hExp ω N).1.2.1
  change normalizedPartitionFunction hd ν β hExp ω k =
    normalizedPartitionFunctionMax hd ν β hExp ω N at he
  rw [← he, ← polymerRevealTotal_at_boundary hd ν β hExp ω N k hk]
  exact (polymerRevealMaximum_spec hd ν β hExp ω N).1 _
    (Nat.mul_le_mul_right (latticeBox d (N + 1)).card hk)

theorem polymerRevealMaximum_le_two_planeMax (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    polymerRevealMaximum hd ν β hExp ω N ≤
      2 * normalizedPartitionFunctionMax hd ν β hExp ω N := by
  exact (polymerRevealMaximum_spec hd ν β hExp ω N).2.2 _
    (fun r _ => polymerRevealTotal_le_planeMax hd ν β hExp ω N r)

theorem integrable_polymerRevealTotal_of_iid {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N r : ℕ) :
    Integrable (fun z => polymerRevealTotal hd ν β hExp (fun j => ω j z) N r) P := by
  obtain ⟨X, hm, hXi, hXL, he⟩ := exists_measurable_iid_versions P ν ω hi hLaw
  apply (integrable_polymerRevealTotal hd ν β hExp P X hm hXi hXL N r).congr
  exact he.mono fun z hz => congrArg (fun η => polymerRevealTotal hd ν β hExp η N r) hz.symm

theorem integrable_polymerRevealMaximum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ) :
    Integrable (fun z => polymerRevealMaximum hd ν β hExp (fun j => ω j z) N) P := by
  let R := N * (latticeBox d (N + 1)).card
  apply integrable_of_finite_maximum P
    (fun (r : Fin (R + 1)) z => polymerRevealTotal hd ν β hExp (fun j => ω j z) N r.val)
  · intro r
    exact integrable_polymerRevealTotal_of_iid hd ν β hExp P ω hi hLaw N r.val
  · intro z r
    exact (polymerRevealMaximum_spec hd ν β hExp (fun j => ω j z) N).1 r.val
      (Nat.le_of_lt_succ r.isLt)
  · intro z
    obtain ⟨r, hr, he⟩ := (polymerRevealMaximum_spec hd ν β hExp (fun j => ω j z) N).2.1
    exact ⟨⟨r, Nat.lt_succ_of_le hr⟩, he⟩

end
end LeanPractice.PathOverlap.Internal
