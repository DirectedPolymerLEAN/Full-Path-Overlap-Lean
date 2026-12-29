-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.Revised.PathIntervalOverlap

import Drafts.PathOverlap.Providers.FavoritePathEnlargement

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap
public section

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
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.exists_favorite_path_enlargement
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
