module

public import Gacs.Paper.Gap15.ClockTail

/-! G · §16.4 → §20.2. Residual inputs concern a real member of the final decoder stamp. Its address and terminal lookback are now theorems. Use the original §15.16 exit charge only for outstanding histories. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


namespace Stage

structure WatchSeat (s : Level) where
  index : Fin s.Q
  turns : ℕ
  cap : ℕ

namespace Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)

def point (z : WatchSeat j.s) := e.seat z.index.val e.stamp

theorem residual (z : WatchSeat j.s)
    (path : Delay j.r j.h e.u (e.point z) z.turns z.cap)
    (wind : j.nearTurn (e.point z) z.turns)
    (price : 2*z.cap ≤ j.s.plan.R*j.s.Q) :
    Nonempty (Slow j.r j.h e.u e.v) :=
  e.of_timed e.stamp_is_last z.index.isLt (e.last_seat z.index).2 path.route wind price

theorem ongoing (paid : j.protectedBand e.y e.a e.u e.v)
    (standby : e.outstanding → WatchSeat j.s)
    (trace : ∀ h, let z := standby h; Delay j.r j.h e.u (e.point z) z.turns z.cap)
    (wind : ∀ h, let z := standby h; j.nearTurn (e.point z) z.turns)
    (price : ∀ h, 2*(standby h).cap ≤ j.s.plan.R*j.s.Q) :
    Nonempty (Slow j.r j.h e.u e.v) := by
  by_cases h : e.outstanding
  · exact e.residual (standby h) (trace h) (wind h) (price h)
  exact e.resolved paid h

end Pending

end Stage

end
end Gacs.Paper.Frontier
