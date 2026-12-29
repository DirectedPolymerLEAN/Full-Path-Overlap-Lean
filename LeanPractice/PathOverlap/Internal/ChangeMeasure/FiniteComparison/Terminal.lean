module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.Rows
import Lean.Elab.Tactic.Omega

/-! The terminal block has no outgoing kernel; zero internal duration remains. -/
open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
public section

theorem terminal_short_le (K u : ℕ → ℝ) (c C : ℝ) (hc : 0<c) (hC : 0≤C)
    (hu : ∀n,0≤u n)
    (hlo : ∀n:ℕ,0<n → c/((n:ℝ)+1)^(3/2:ℝ)≤K n)
    (hhi : ∀n:ℕ,0<n → K n≤C/((n:ℝ)+1)^(3/2:ℝ))
    (L s p r : ℕ) (hL : 4≤L) (hp : p≤s) (hr : r≤L/4)
    (hU : 0<∑t∈Finset.range (L/4+1),u t) :
    (∑a∈Finset.Icc (s+1) (s+L),
      if s+L-a≤r then K (a-p)*u (s+L-a) else 0) ≤
      ((3*C/c)*((∑t∈Finset.range (r+1),u t)/(∑t∈Finset.range (L/4+1),u t)))*
        ∑a∈Finset.Icc (s+1) (s+L),K (a-p)*u (s+L-a) := by
  have hquarter := quarter_half_bounds L hL
  have h := column_short_le K u c C hc hC hu hlo hhi (L/4) (s+1) (s+L) p r
    (by omega) (by omega) (by omega) (by omega) hr hU
  simpa only [mul_comm] using h

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison
