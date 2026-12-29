module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Cesaro means over the physical positive indices 1 through N. -/

open Set Filter
open scoped BigOperators Topology

namespace LeanPractice.PathOverlap.Internal
@[expose] public section

noncomputable def positiveCesaroMean (u : ℕ+ → ℝ) (N : ℕ+) : ℝ :=
  (∑ n : ↥(Finset.Icc (1 : ℕ) N.val), u
    ⟨n.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp n.property).1⟩) /
      (N.val : ℝ)

theorem positiveCesaroMean_tendsto {u : ℕ+ → ℝ} {l : ℝ}
    (hu : Tendsto u atTop (𝓝 l)) : Tendsto (positiveCesaroMean u) atTop (𝓝 l) := by
  have hsucc : Tendsto Nat.succPNat atTop atTop :=
    tendsto_atTop_atTop_of_monotone Nat.succPNat_mono fun n => ⟨n.val, by
      change n.val ≤ n.val + 1
      omega⟩
  have h := (hu.comp hsucc).cesaro.comp tendsto_PNat_val_atTop_atTop
  have hsum (N : ℕ+) :
      (∑ n : ↥(Finset.Icc (1 : ℕ) N.val), u
        ⟨n.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp n.property).1⟩) =
      ∑ k ∈ Finset.range N.val, u (Nat.succPNat k) := by
    classical
    apply Finset.sum_bij (fun n _ => n.val - 1)
    · intro n _
      have hn := Finset.mem_Icc.mp n.property
      simp only [Finset.mem_range]
      omega
    · intro n _ m _ hnm
      apply Subtype.ext
      have hn := Finset.mem_Icc.mp n.property
      have hm := Finset.mem_Icc.mp m.property
      omega
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      refine ⟨⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _, ?_⟩
      simp only [Nat.add_sub_cancel]
    · intro n _
      apply congrArg u
      apply Subtype.ext
      have hn := Finset.mem_Icc.mp n.property
      change n.val = n.val - 1 + 1
      omega
  apply h.congr'
  exact Eventually.of_forall fun N => by
    dsimp only [Function.comp_def, positiveCesaroMean]
    rw [hsum N, div_eq_inv_mul]

/-- Pure finite-sum algebra for the averaged response/secant bound. -/
theorem finite_mean_secant_defect {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (L C c p δ : ℝ)
    (hcard : (Fintype.card ι : ℝ) = p) (hp : p ≠ 0) (hc : c ≠ 0) (hδ : δ ≠ 0) :
    (C / p) * (∑ i, (L - (u i - v i) / δ) / c) =
      (C / c) * (L - ((∑ i, u i) / p - (∑ i, v i) / p) / δ) := by
  classical
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hcard, ← Finset.sum_div, Finset.sum_sub_distrib]
  field_simp [hp, hc, hδ]

end
end LeanPractice.PathOverlap.Internal
