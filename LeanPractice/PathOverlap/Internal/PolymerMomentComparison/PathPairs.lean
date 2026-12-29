module

public import LeanPractice.PathOverlap.Internal.PolymerMomentComparison.FieldPairs
public import LeanPractice.PathOverlap.Internal.PolymerMomentComparison.PairProducts
public import LeanPractice.PathOverlap.Internal.PolymerMomentComparison.PairGeometry
public import LeanPractice.PathOverlap.Internal.PolymerMomentComparison.PathWeights
public import LeanPractice.PathOverlap.Frozen.WalkPinning.CollisionCount

/-! Exact finite two-path expectation on the approved positive-time walk carrier.
Each physical-time block is integrable before its expectation is factored. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal
namespace LeanPractice.PathOverlap.Internal.PolymerMomentComparison
public section

theorem path_pair_moments {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (hχ : normalizedDisorderWeightVariance ν β hExp ≠ ∞)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hI : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (s t : WalkSteps d N) :
    Integrable (fun z =>
      (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * polymerPathWeight hd β (fun j => ω j z) s) *
      (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * polymerPathWeight hd β (fun j => ω j z) t)) P ∧
    (∫ z,
      (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * polymerPathWeight hd β (fun j => ω j z) s) *
      (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * polymerPathWeight hd β (fun j => ω j z) t) ∂P) =
      (1 + (normalizedDisorderWeightVariance ν β hExp).toReal) ^ walkCollisionCount hd s t := by
  classical
  let I := ↥(Finset.Icc (1 : ℕ) N)
  let time (k : I) : ℕ+ := ⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
    (Finset.mem_Icc.mp k.property).1⟩
  let A (k : I) : ℕ+ × LatticeSite d :=
    (time k, walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)
  let B (k : I) : ℕ+ × LatticeSite d :=
    (time k, walkPositionAt hd t k.val (Finset.mem_Icc.mp k.property).2)
  let Y (q : ℕ+ × LatticeSite d) (z : Ω) := normalizedDisorderWeight ν β hExp (ω q z)
  let m : ℝ := 1 + (normalizedDisorderWeightVariance ν β hExp).toReal
  have htime : Function.Injective time := by
    intro i j hij
    apply Subtype.ext
    exact congrArg PNat.val hij
  have hsep : ∀ i j, i ≠ j → A i ≠ A j ∧ A i ≠ B j ∧ B i ≠ A j ∧ B i ≠ B j :=
    separated_pair_coordinates time htime
      (fun k => walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)
      (fun k => walkPositionAt hd t k.val (Finset.mem_Icc.mp k.property).2)
  have hAE (q : ℕ+ × LatticeSite d) : AEMeasurable (Y q) P :=
    field_weight_aemeasurable ν β hExp P (ω q) (hLaw q)
  have hYI : iIndepFun Y P := independent_weights ν β hExp P ω hI
  have hblocks (k : I) : Integrable (fun z => Y (A k) z * Y (B k) z) P ∧
      (∫ z, Y (A k) z * Y (B k) z ∂P) = if A k = B k then m else 1 := by
    have h := field_pair_moments ν β hExp hχ P ω hI hLaw (A k) (B k)
    constructor
    · exact h.1
    · by_cases hab : A k = B k
      · simpa only [Y, m, hab, ite_true] using h.2
      · simpa only [Y, m, hab, ite_false] using h.2
  obtain ⟨hint, hval⟩ := integral_prod_pairs P Y hAE hYI A B hsep
    Finset.univ (fun k _ => (hblocks k).1)
  have heq (z : Ω) :
      (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * polymerPathWeight hd β (fun j => ω j z) s) *
      (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * polymerPathWeight hd β (fun j => ω j z) t) =
      ∏ k : I, Y (A k) z * Y (B k) z := by
    rw [normalized_path_as_prod hd ν β hExp, normalized_path_as_prod hd ν β hExp,
      Finset.prod_mul_distrib]
  constructor
  · exact hint.congr (.of_forall fun z => (heq z).symm)
  · rw [integral_congr_ae (.of_forall heq), hval]
    calc
      (∏ k : I, ∫ z, Y (A k) z * Y (B k) z ∂P) =
          ∏ k : I, if A k = B k then m else 1 :=
        Finset.prod_congr rfl (fun k _ => (hblocks k).2)
      _ = m ^ (∑ k : I, if A k = B k then 1 else 0) :=
        prod_meeting_factors (fun k : I => A k = B k) m Finset.univ
      _ = m ^ walkCollisionCount hd s t := by
        congr 1
        unfold walkCollisionCount
        apply Finset.sum_congr rfl
        intro k _
        simp only [A, B, Prod.mk.injEq, true_and]

end
end LeanPractice.PathOverlap.Internal.PolymerMomentComparison
