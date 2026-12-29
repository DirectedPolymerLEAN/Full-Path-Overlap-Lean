module

public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! A bounded nonnegative comparison for real upper limits. -/

open Filter
open scoped Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem limsup_le_const_mul_limsup {ι : Type*} {F : Filter ι} [F.NeBot]
    {q p : ι → ℝ} {K : ℝ} (hK : 0 ≤ K) (hq : ∀ n, 0 ≤ q n)
    (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (he : ∀ᶠ n in F, q n ≤ K * p n) :
    limsup q F ≤ K * limsup p F := by
  have hpb : IsBoundedUnder (· ≤ ·) F p :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall (fun n => (hp n).2))
  have hmb : IsBoundedUnder (· ≤ ·) F (fun n => K * p n) :=
    isBoundedUnder_of_eventually_le (a := K)
      (Eventually.of_forall (fun n => by
        simpa only [mul_one] using (mul_le_mul_of_nonneg_left (hp n).2 hK)))
  have hmul : limsup (fun n => K * p n) F ≤ K * limsup p F := by
    have heq : ((fun _ : ι => K) * p) = (fun n => K * p n) := rfl
    simpa only [heq, limsup_const] using
      (limsup_mul_le (u := fun _ : ι => K) (v := p)
        (Frequently.of_forall (fun _ => hK))
        (isBoundedUnder_of_eventually_le (a := K) (Eventually.of_forall (fun _ => le_rfl)))
        (Eventually.of_forall (fun n => (hp n).1)) hpb)
  exact (limsup_le_limsup he (isCoboundedUnder_le_of_le F hq) hmb).trans hmul

end
end LeanPractice.PathOverlap.Internal
