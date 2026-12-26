module

public import Gacs.Paper.Gap15.ClockBodyDrift
public import Gacs.Paper.S17.RidgePeriod

/-! A sharper count of calls. Calls are at least 402/403 of a dwell apart, so a stretch of n dwells holds at most
about 1.0025 n of them, not 2n. A mark delay of 3,200,000 calls therefore outlasts 3,090,000 dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} (j : Stage p d) {x : ℤ} {n : ℕ} {a b : Time}

theorem grid_tight (r : MemberRun j.A x a b) (g : PairGrid j.A.h x x a b)
    (length : b ≤ a+(n:Time)*j.s.high) : 402*g.n ≤ 403*n+804 := by
  rcases Nat.lt_or_ge g.n 2 with small|big
  · omega
  obtain ⟨m,hm⟩ : ∃ m, g.n = m+2 := ⟨g.n-2,by omega⟩
  have k : m+1 < g.n := by omega
  have q := le_of_add_le_add_left ((interior_toll g r _ k).trans ((g.point k.le).2.1.trans length))
  have pos : 0 < j.s.low := j.M.P.pos
  have paid : 402*j.s.high ≤ 403*j.s.low := by
    unfold Level.high Level.low
    exact_mod_cast j.s.plan.lock_cost j.s.n
  change (m:Time)*j.s.low ≤ (n:Time)*j.s.high at q
  have step : ((402*m:ℕ):Time)*j.s.low ≤ ((403*n:ℕ):Time)*j.s.low := by
    calc ((402*m:ℕ):Time)*j.s.low = 402*((m:Time)*j.s.low) := by push_cast; ring
      _ ≤ 402*((n:Time)*j.s.high) := mul_le_mul_of_nonneg_left q zero_le
      _ = (n:Time)*(402*j.s.high) := by ring
      _ ≤ (n:Time)*(403*j.s.low) := mul_le_mul_of_nonneg_left paid zero_le
      _ = _ := by push_cast; ring
  have := le_of_mul_le_mul_right step pos
  have : 402*m ≤ 403*n := by exact_mod_cast this
  omega

/-- 3,090,000 dwells hold fewer calls than a nearly full mark delay. -/
theorem grid_long (r : MemberRun j.A x a b) (g : PairGrid j.A.h x x a b)
    (length : b ≤ a+((3090000:ℕ):Time)*j.s.high) : g.n ≤ 3097690 := by
  have := j.grid_tight r g length
  omega
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.grid_long
