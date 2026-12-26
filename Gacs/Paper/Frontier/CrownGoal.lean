module

public import Gacs.Paper.Gap15.ClockRecoveryFinal

/-! The last genuine observation carries a maximal eligible clock.
Use the very same physical §16.4 delay trace at this fixed endpoint.
Only the final change of position costs extra. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)

/-- All clock choices, turn and cost bounds are to be supplied on the
actual final row without assuming any clock trace exists. A trace at
any earlier admissible choice must suffice. The larger cap must still
leave the advertised six-dwell margin before the upper deadline. -/
def CrownGoal : Prop :=
  ∃ z : WatchSeat j.s,
    j.nearTurn (e.point z) z.turns ∧
    z.cap = j.s.plan.R*j.s.Q/2 + linkPrice*(2*j.s.Q) ∧
    (∀ w : WatchSeat j.s,
      j.nearTurn (e.point w) w.turns → 2*w.cap ≤ j.s.plan.R*j.s.Q →
      Delay j.r j.h e.u (e.point w) w.turns w.cap →
      Delay j.r j.h e.u (e.point z) z.turns z.cap) ∧
    (Delay j.r j.h e.u (e.point z) z.turns z.cap →
      e.v + 6*j.s.high < e.u + j.s.next.high)

end Stage.Pending
end
end Gacs.Paper.Frontier
